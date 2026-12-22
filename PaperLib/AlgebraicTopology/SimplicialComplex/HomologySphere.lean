module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.Algebra.Field.ZMod

import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex

/-!
# Simplicial Homology Spheres and Inductive PL-Sphereness Criteria

Active-vertex complex restriction, field-coefficient and $\mathbb{Z}_2$-homology spheres for
abstract simplicial complexes, the theorem that every combinatorial $d$-sphere and its proper face
links are homology spheres over any division ring, unconditional combinatorial-sphere recognition
for finite combinatorial manifolds in dimension `0` and with vertex excess `|V| - (k + 1) ≤ 1`,
and an inductive link-based PL-sphereness characterization on finite closed weak pseudomanifolds
parameterized by an arbitrary vertex-excess bound `p`.

## Main declarations

- `PaperLib.PreAbstractSimplicialComplex.activeComplex`,
  `PaperLib.PreAbstractSimplicialComplex.activeComplex_def`,
  `PaperLib.PreAbstractSimplicialComplex.mem_activeComplex_iff`,
  `PaperLib.PreAbstractSimplicialComplex.map_val_activeComplex`,
  `PaperLib.PreAbstractSimplicialComplex.link_ridge_isCombinatorialSphere_zero`:
  restriction of a precomplex to its active vertex set and $0$-sphere ridge links in closed weak
  pseudomanifolds.
- `PaperLib.AbstractSimplicialComplex.IsHomologySphere`,
  `PaperLib.AbstractSimplicialComplex.isHomologySphere_def`,
  `PaperLib.AbstractSimplicialComplex.isHomologySphere_iff`,
  `PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere`,
  `PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_def`,
  `PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff`,
  `PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber`,
  `PaperLib.AbstractSimplicialComplex.isHomologySphere_of_isCombinatorialSphere`,
  `PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_of_isCombinatorialSphere`,
  `PaperLib.AbstractSimplicialComplex.isHomologySphere_link_of_isCombinatorialSphere`,
  `PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_link_of_isCombinatorialSphere`:
  homology spheres over arbitrary division rings and $\mathbb{Z}_2$, and homology-sphere
  consequences of combinatorial sphereness.
- `PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_of_isCombinatorialManifold_zero`,
  `PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_of_excess_le_one`:
  unconditional combinatorial-sphere recognition under standard Lean axioms in dimension `0` and
  for vertex excess `|V| - (k + 1) ≤ 1`.
- `PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_of_forall_link_isZMod2HomologySphere`,
  `PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_iff_forall_link_isZMod2HomologySphere`,
  `PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_iff_forall_link_excess_le_one`:
  inductive PL-sphereness criteria on finite closed weak pseudomanifolds.
- `PaperLib.AbstractSimplicialComplex.isHomologySphere_standardSuccSimplexBoundary_one`,
  `PaperLib.AbstractSimplicialComplex.not_isHomologySphere_top_fin_three`,
  `PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_standardSuccSimplexBoundary_one`,
  `PaperLib.AbstractSimplicialComplex.not_isCombinatorialManifold_top_fin_three`:
  concrete positive and negative examples on `Fin 3`.

## References

* J. R. Munkres, *Elements of Algebraic Topology* (2018), CRC Press,
  doi:10.1201/9780429493911.
* C. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972),
  Springer-Verlag, doi:10.1007/978-3-642-81735-9.
* R. P. Stanley, *Combinatorics and Commutative Algebra* (1996), Birkhäuser,
  doi:10.1007/b139094.
* B. Bagchi and B. Datta, *Combinatorial triangulations of homology spheres* (2005),
  Discrete Mathematics, doi:10.1016/j.disc.2005.06.026.
* Suyoung Choi, Hyeontae Jang, Mathieu Vallée, *The characterization of $(n-1)$-spheres with
  $n+4$ vertices having maximal Buchstaber number*, arXiv:2301.00806 (2023) (source licensed
  under CC BY 4.0).

## Tags

simplicial complex, homology sphere, combinatorial sphere, combinatorial manifold, vertex link
-/

public section

open Finset

universe u v

/-! ### 1. Active-vertex complex restriction and ridge links -/

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section ActiveComplex

/-- The abstract simplicial complex obtained by restricting a precomplex `K` to its active vertex
set `{v : ι // ({v} : Finset ι) ∈ K}`. -/
@[expose] def activeComplex {ι : Type*} (K : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex {v : ι // ({v} : Finset ι) ∈ K} where
  faces := {σ | σ.map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K) ∈ K}
  isRelLowerSet_faces := fun {_} hσ ↦ ⟨map_nonempty.mp (K.isRelLowerSet_faces hσ).1,
    fun {_} hτσ hτne ↦ (K.isRelLowerSet_faces hσ).2 (map_subset_map.mpr hτσ) hτne.map⟩
  singleton_mem := fun x ↦ by
    simpa only [Set.mem_ofPred_eq, map_singleton, Function.Embedding.coe_subtype] using x.property

/-- Definitional equation for `PaperLib.PreAbstractSimplicialComplex.activeComplex`. -/
theorem activeComplex_def {ι : Type*} (K : PreAbstractSimplicialComplex ι) :
    (activeComplex K).faces =
      {σ | σ.map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K) ∈ K} := by rfl

/-- Face membership characterization for `PaperLib.PreAbstractSimplicialComplex.activeComplex`. -/
@[simp, grind =]
theorem mem_activeComplex_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {σ : Finset {v : ι // ({v} : Finset ι) ∈ K}} :
    σ ∈ activeComplex K ↔
      σ.map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K) ∈ K := by rfl

/-- Mapping `activeComplex K` forward by `Subtype.val` recovers `K`. -/
@[simp]
theorem map_val_activeComplex {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    (activeComplex K).toPreAbstractSimplicialComplex.map Subtype.val = K := SetLike.ext fun τ ↦ by
  rw [mem_map_iff]
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ hEq ▸ (by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_activeComplex_iff, map_eq_image] at hσ
      exact hσ), fun hτ ↦ ?_⟩
  let σ : Finset {v : ι // ({v} : Finset ι) ∈ K} :=
    τ.attach.image fun x ↦ ⟨x.val, singleton_mem_of_mem hτ x.property⟩
  have himg : σ.image Subtype.val = τ := ext fun y ↦ by
    simp only [σ, mem_image, mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨w, _, ⟨z, hz, h1⟩, h2⟩ ↦ by
        have hzw : z = w := congrArg (Subtype.val : {v : ι // ({v} : Finset ι) ∈ K} → ι) h1
        exact h2 ▸ hzw ▸ hz,
      fun hy ↦ ⟨y, singleton_mem_of_mem hτ hy, ⟨y, hy, rfl⟩, rfl⟩⟩
  refine ⟨σ, ?_, himg⟩
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff,
    map_eq_image]
  exact himg.symm ▸ hτ

/-- In a closed weak `d`-pseudomanifold `K`, the link of every `d`-ridge `ρ` is a combinatorial
$0$-sphere. -/
theorem link_ridge_isCombinatorialSphere_zero {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsClosedWeakPseudomanifold d)
    {ρ : Finset ι} (hρ : K.IsRidge d ρ) : (K.link ρ).IsCombinatorialSphere 0 := by
  obtain ⟨hKw, hbot⟩ := isClosedWeakPseudomanifold_iff.mp hK
  obtain ⟨hρr, σ₁, σ₂, hne, hset⟩ := isInteriorRidge_iff_exists_pair.mp
    ((hKw.isBoundaryRidge_or_isInteriorRidge hρ).resolve_left
      (pseudomanifoldBoundary_eq_bot_iff.mp hbot ρ))
  have hρc : ρ.card = d := (isRidge_iff.mp hρr).2
  have hex : ∀ σ ∈ K.incidentFacets d ρ, ∃ v : ι, v ∉ ρ ∧ σ = insert v ρ := fun σ hσ ↦ by
    obtain ⟨_, hρσ, hσc⟩ := mem_incidentFacets_iff.mp hσ
    obtain ⟨v, hv⟩ := card_eq_one.mp (by
      rw [card_sdiff_of_subset hρσ, hσc, hρc]; omega : (σ \ ρ).card = 1)
    exact ⟨v, (mem_sdiff.mp (hv.symm ▸ mem_singleton_self v)).2,
      by rw [← sdiff_union_of_subset hρσ, hv, singleton_union]⟩
  have hσ₁ : σ₁ ∈ K.incidentFacets d ρ := hset.symm ▸ Set.mem_insert _ _
  have hσ₂ : σ₂ ∈ K.incidentFacets d ρ :=
    hset.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  obtain ⟨v₁, hv₁ρ, hσ₁eq⟩ := hex σ₁ hσ₁
  obtain ⟨v₂, hv₂ρ, hσ₂eq⟩ := hex σ₂ hσ₂
  have hvne : v₁ ≠ v₂ := fun h ↦ hne (by rw [hσ₁eq, hσ₂eq, h])
  suffices K.link ρ = simplexBoundary {v₁, v₂} from
    this ▸ isCombinatorialSphere_simplexBoundary (card_pair hvne)
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_link_nonempty, mem_simplexBoundary]
  refine ⟨fun ⟨hτne, hdisj, hunion⟩ ↦ ⟨hτne, ?_⟩, fun ⟨hτne, hτss⟩ ↦ ?_⟩
  · have hle := hKw.isPure.card_le hunion
    rw [card_union_of_disjoint hdisj, hρc] at hle
    obtain ⟨x, rfl⟩ := card_eq_one.mp (by have := card_pos.mpr hτne; omega : τ.card = 1)
    have hinc : insert x ρ ∈ K.incidentFacets d ρ := mem_incidentFacets_iff.mpr
      ⟨by rwa [← singleton_union], subset_insert x ρ,
        by rw [card_insert_of_notMem (disjoint_singleton_left.mp hdisj), hρc]⟩
    rw [hset] at hinc
    have hxv : x = v₁ ∨ x = v₂ := hinc.imp
      (fun h ↦ (mem_insert.mp (h.symm ▸ hσ₁eq ▸ mem_insert_self v₁ ρ)).resolve_right hv₁ρ |>.symm)
      (fun h ↦ (mem_insert.mp (h.symm ▸ hσ₂eq ▸ mem_insert_self v₂ ρ)).resolve_right hv₂ρ |>.symm)
    exact Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (by
      rcases hxv with rfl | rfl <;> simp), fun h ↦ by
      have := congrArg card h; rw [card_singleton, card_pair hvne] at this; omega⟩
  · have hlt := card_lt_card hτss; rw [card_pair hvne] at hlt
    obtain ⟨x, rfl⟩ := card_eq_one.mp (by have := card_pos.mpr hτne; omega : τ.card = 1)
    rcases mem_insert.mp (singleton_subset_iff.mp hτss.subset) with rfl | hx2
    · exact ⟨singleton_nonempty x, disjoint_singleton_left.mpr hv₁ρ, by
        rw [singleton_union, ← hσ₁eq]; exact (mem_incidentFacets_iff.mp hσ₁).1⟩
    · rw [mem_singleton] at hx2; subst hx2
      exact ⟨singleton_nonempty x, disjoint_singleton_left.mpr hv₂ρ, by
        rw [singleton_union, ← hσ₂eq]; exact (mem_incidentFacets_iff.mp hσ₂).1⟩

end ActiveComplex

end PaperLib.PreAbstractSimplicialComplex

/-! ### 2. Homology spheres over division rings and $\mathbb{Z}_2$ -/

namespace PaperLib.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

section HomologySphereDef

/-- An abstract simplicial complex `K` is an **`𝔽`-homology `d`-sphere** if its Betti numbers over
the division ring `𝔽` match those of the `d`-sphere: `β_k(K; 𝔽) = δ_{k, 0} + δ_{k, d}`. -/
@[expose] def IsHomologySphere {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (d : ℕ) : Prop :=
  ∀ k : ℕ, K.bettiNumber 𝔽 k = (if k = 0 then 1 else 0) + (if k = d then 1 else 0)

/-- Definitional equation for `PaperLib.AbstractSimplicialComplex.IsHomologySphere`. -/
theorem isHomologySphere_def {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (𝔽 : Type*) [DivisionRing 𝔽] (d : ℕ) :
    IsHomologySphere K 𝔽 d =
      (∀ k : ℕ, K.bettiNumber 𝔽 k = (if k = 0 then 1 else 0) + (if k = d then 1 else 0)) := by rfl

/-- Characterization of `PaperLib.AbstractSimplicialComplex.IsHomologySphere`. -/
theorem isHomologySphere_iff {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {𝔽 : Type*} [DivisionRing 𝔽] {d : ℕ} :
    IsHomologySphere K 𝔽 d ↔
      ∀ k : ℕ, K.bettiNumber 𝔽 k = (if k = 0 then 1 else 0) + (if k = d then 1 else 0) := by rfl

/-- An abstract simplicial complex `K` is a **$\mathbb{Z}_2$-homology `d`-sphere** if it is a
homology `d`-sphere over `ZMod 2`. -/
@[expose] def IsZMod2HomologySphere {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  IsHomologySphere K (ZMod 2) d

/-- Definitional equation for `PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere`. -/
theorem isZMod2HomologySphere_def {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (d : ℕ) :
    IsZMod2HomologySphere K d = IsHomologySphere K (ZMod 2) d := by rfl

/-- Characterization of `PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere`. -/
theorem isZMod2HomologySphere_iff {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} :
    IsZMod2HomologySphere K d ↔ IsHomologySphere K (ZMod 2) d := by rfl

/-- Explicit Betti-number characterization of
`PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere`. -/
theorem isZMod2HomologySphere_iff_bettiNumber {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} :
    IsZMod2HomologySphere K d ↔
      ∀ k : ℕ, K.bettiNumber (ZMod 2) k =
        (if k = 0 then 1 else 0) + (if k = d then 1 else 0) := by rfl

end HomologySphereDef

section FromCombinatorialSphere

private lemma bettiNumber_eq_of_orderEmbedding_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} (f : α ↪o β)
    (hmap : K.toPreAbstractSimplicialComplex.map f = L.toPreAbstractSimplicialComplex)
    (𝔽 : Type*) [DivisionRing 𝔽] (q : ℕ) : K.bettiNumber 𝔽 q = L.bettiNumber 𝔽 q := by
  have hmem {σ : Finset α} (hσ : σ ∈ K) : σ.map f.toEmbedding ∈ L := by
    rw [← mem_toPreAbstractSimplicialComplex, ← hmap,
      _root_.PreAbstractSimplicialComplex.mem_map_iff]
    exact ⟨σ, hσ, (Finset.map_eq_image (f := f.toEmbedding) (s := σ)).symm⟩
  have hpre (τ : Finset β) (hτ : τ ∈ L) : ∃ σ ∈ K, σ.map f.toEmbedding = τ := by
    rw [← mem_toPreAbstractSimplicialComplex, ← hmap,
      _root_.PreAbstractSimplicialComplex.mem_map_iff] at hτ
    obtain ⟨σ, hσ, hEq⟩ := hτ
    exact ⟨σ, hσ, (Finset.map_eq_image (f := f.toEmbedding) (s := σ)).trans hEq⟩
  let eCell (m : ℕ) : K.RealizationCell m ≃ L.RealizationCell m :=
    { toFun := fun c ↦ ⟨⟨c.val.val.map f.toEmbedding, hmem c.val.property⟩, by rw [card_map,
        c.property]⟩,
      invFun := fun d ↦
        let h := hpre d.val.val d.val.property
        ⟨⟨h.choose, h.choose_spec.1⟩, by
          have := congrArg card h.choose_spec.2; rwa [card_map, d.property] at this⟩,
      left_inv := fun c ↦ RealizationCell.ext
        (Finset.map_injective f.toEmbedding ((hpre _ (hmem c.val.property)).choose_spec.2)),
      right_inv := fun d ↦ RealizationCell.ext ((hpre d.val.val d.val.property).choose_spec.2) }
  have hve (m : ℕ) (c : K.RealizationCell m) :
      ⇑(eCell m c).vertexEmbedding = f ∘ c.vertexEmbedding := by
    refine ((eCell m c).strictMono_vertexEmbedding.range_inj_of_wellFoundedLT
      (f.strictMono.comp c.strictMono_vertexEmbedding)).mp (Set.ext fun y ↦ ?_)
    have h1 : y ∈ Finset.univ.image (eCell m c).vertexEmbedding ↔
        y ∈ (Finset.univ.image c.vertexEmbedding).map f.toEmbedding := by
      rw [RealizationCell.image_vertexEmbedding, RealizationCell.image_vertexEmbedding]; rfl
    simpa only [Set.mem_range, Function.comp_apply, mem_image, mem_univ, true_and, mem_map,
      RelEmbedding.coe_toEmbedding, exists_exists_eq_and] using h1
  have hface (m : ℕ) (c : K.RealizationCell (m + 1)) (j : Fin (m + 2)) :
      (eCell (m + 1) c).face j = eCell m (c.face j) := by
    apply RealizationCell.ext
    have h1 : ((eCell (m + 1) c).face j).val.val =
        (c.val.val.map f.toEmbedding).erase ((eCell (m + 1) c).vertexEmbedding j) :=
      RealizationCell.face_val _ _
    have h2 : (eCell m (c.face j)).val.val =
        (c.val.val.erase (c.vertexEmbedding j)).map f.toEmbedding :=
      congrArg (·.map f.toEmbedding) (RealizationCell.face_val _ _)
    rw [h1, h2, congrFun (hve (m + 1) c) j]
    exact Finset.ext fun y ↦ by simp only [mem_erase, mem_map]; aesop
  let eChain (m : ℕ) :
      TauCeti.OrderedSimplicialChain K 𝔽 m ≃ₗ[𝔽] TauCeti.OrderedSimplicialChain L 𝔽 m :=
    { toFun := Finsupp.mapDomain (eCell m), invFun := Finsupp.mapDomain (eCell m).symm,
      left_inv := fun _ ↦ by
        rw [← Finsupp.mapDomain_comp, Equiv.symm_comp_self, Finsupp.mapDomain_id],
      right_inv := fun _ ↦ by
        rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id],
      map_add' := fun _ _ ↦ Finsupp.mapDomain_add,
      map_smul' := fun _ _ ↦ Finsupp.mapDomain_smul _ _ }
  have hbd (m : ℕ) (x : TauCeti.OrderedSimplicialChain K 𝔽 (m + 1)) :
      eChain m (TauCeti.OrderedSimplicialChain.boundary 𝔽 m x) =
        TauCeti.OrderedSimplicialChain.boundary 𝔽 m (eChain (m + 1) x) := by
    have hcomp :
        (eChain m).toLinearMap.comp (TauCeti.OrderedSimplicialChain.boundary 𝔽 m) =
          (TauCeti.OrderedSimplicialChain.boundary 𝔽 m).comp (eChain (m + 1)).toLinearMap := by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      change eChain m (TauCeti.OrderedSimplicialChain.boundary 𝔽 m (Finsupp.single c 1)) =
        TauCeti.OrderedSimplicialChain.boundary 𝔽 m (eChain (m + 1) (Finsupp.single c 1))
      rw [TauCeti.OrderedSimplicialChain.boundary_single, map_sum,
        show (eChain (m + 1)) (Finsupp.single c 1) = Finsupp.single (eCell (m + 1) c) 1 from
          Finsupp.mapDomain_single, TauCeti.OrderedSimplicialChain.boundary_single]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, show (eChain m) (Finsupp.single (c.face j) 1) =
          Finsupp.single (eCell m (c.face j)) 1 from Finsupp.mapDomain_single, hface]
    exact LinearMap.congr_fun hcomp x
  have : IsEmpty (K.OrderedPrevCell 0) := ⟨PEmpty.elim⟩
  have : IsEmpty (L.OrderedPrevCell 0) := ⟨PEmpty.elim⟩
  let ePrev : (m : ℕ) → K.OrderedPrevChain 𝔽 m ≃ₗ[𝔽] L.OrderedPrevChain 𝔽 m
    | 0 => LinearEquiv.ofSubsingleton _ _
    | m + 1 => eChain m
  have hout (m : ℕ) (x : TauCeti.OrderedSimplicialChain K 𝔽 m) :
      ePrev m (K.orderedOutBoundary 𝔽 m x) = L.orderedOutBoundary 𝔽 m (eChain m x) := by
    cases m with | zero => exact Subsingleton.elim _ _ | succ m => exact hbd m x
  let fK : LinearMap.ker (K.orderedOutBoundary 𝔽 q) ≃ₗ[𝔽]
      LinearMap.ker (L.orderedOutBoundary 𝔽 q) :=
    { toFun := fun x ↦ ⟨eChain q x.val, LinearMap.mem_ker.mpr (by
        rw [← hout q x.val, LinearMap.mem_ker.mp x.property, map_zero])⟩,
      invFun := fun y ↦ ⟨(eChain q).symm y.val, LinearMap.mem_ker.mpr (by
        apply (ePrev q).injective; rw [map_zero, hout q, (eChain q).apply_symm_apply]
        exact LinearMap.mem_ker.mp y.property)⟩,
      left_inv := fun x ↦ Subtype.ext ((eChain q).symm_apply_apply x.val),
      right_inv := fun y ↦ Subtype.ext ((eChain q).apply_symm_apply y.val),
      map_add' := fun x y ↦ Subtype.ext (map_add (eChain q) x.val y.val),
      map_smul' := fun r x ↦ Subtype.ext (map_smul (eChain q) r x.val) }
  exact (Submodule.Quotient.equiv _ _ fK (by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
      Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
      refine ⟨eChain (q + 1) w, ?_⟩
      have hxy' : eChain q x = y := congrArg Subtype.val hxy
      rw [← hbd, hw, hxy']
    · rintro ⟨u, hu⟩
      refine ⟨⟨(eChain q).symm y, LinearMap.mem_ker.mpr (by
          apply (ePrev q).injective; rw [map_zero, hout q, (eChain q).apply_symm_apply]
          exact LinearMap.mem_ker.mp hy)⟩,
        ⟨(eChain (q + 1)).symm u, (eChain q).injective (by
          rw [hbd, (eChain (q + 1)).apply_symm_apply, (eChain q).apply_symm_apply, hu])⟩,
        Subtype.ext ((eChain q).apply_symm_apply y)⟩)).finrank_eq

private lemma isHomologySphere_ulift_fin {m d : ℕ} (𝔽 : Type v) [DivisionRing 𝔽]
    [LinearOrder (ULift.{v} (Fin m))] (L : AbstractSimplicialComplex (ULift.{v} (Fin m)))
    (hLsph : L.toPreAbstractSimplicialComplex.IsCombinatorialSphere d) :
    IsHomologySphere L 𝔽 d := by
  intro q
  let r₁ := L.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (L := (⊤ : AbstractSimplicialComplex (ULift.{v} (Fin m))))
    (Function.Embedding.refl (ULift.{v} (Fin m)))
    (by simpa only [Function.Embedding.coe_refl] using _root_.PreAbstractSimplicialComplex.map_id)
    rfl (_root_.PreAbstractSimplicialComplex.le_top _)
  obtain ⟨r₂⟩ := hLsph.nonempty_homeomorph_sphere
    (A := (⊤ : AbstractSimplicialComplex (ULift.{v} (Fin m))))
    (_root_.PreAbstractSimplicialComplex.le_top _)
  let r₃ := TauCeti.sphereHomeomorphOfFinrankEq
    (E := EuclideanSpace ℝ (Fin (d + 1))) (F := EuclideanSpace ℝ (ULift.{v} (Fin (d + 1))))
    ((finrank_euclideanSpace_fin (𝕜 := ℝ)).trans
      (TauCeti.finrank_euclideanSpace_ulift_fin.{v} (d + 1)).symm)
  let r : L.Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (ULift.{v} (Fin (d + 1)))) 1 :=
    (r₁.trans r₂).trans r₃
  let F := (AlgebraicTopology.singularHomologyFunctor.{v} (ModuleCat.{v} 𝔽) q).obj
    (ModuleCat.of 𝔽 𝔽)
  have hfr : Module.finrank 𝔽
      (F.obj (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (ULift.{v} (Fin (d + 1)))) 1))) =
      (if q = d then 1 else 0) + if q = 0 then 1 else 0 := by
    simpa [F, Module.finrank_self] using
      ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
        (k := 𝔽) (M := ModuleCat.of 𝔽 𝔽) (E := EuclideanSpace ℝ (ULift.{v} (Fin (d + 1))))
        (TauCeti.finrank_euclideanSpace_ulift_fin.{v} (d + 1)) q
  rw [← L.finrank_orderedSimplicialChainComplex_homology 𝔽 q,
    ((TauCeti.orderedSimplicialHomologyIsoSingularHomology L 𝔽 q) ≪≫
      F.mapIso (TopCat.isoOfHomeo (X := TopCat.of L.Realization)
        (Y := TopCat.of _) r)).toLinearEquiv.finrank_eq,
    hfr, add_comm]

/-- Every combinatorial `d`-sphere is an `𝔽`-homology `d`-sphere over any division ring `𝔽`. -/
theorem isHomologySphere_of_isCombinatorialSphere {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere d) :
    IsHomologySphere K 𝔽 d := by
  have hfinV : Finite {v : ι // ({v} : Finset ι) ∈ K} := by
    have : Finite (K.toPreAbstractSimplicialComplex.faces : Set (Finset ι)) :=
      hK.finite_faces.to_subtype
    exact Finite.of_injective (fun v : {v : ι // ({v} : Finset ι) ∈ K} ↦
        (⟨{v.val}, v.property⟩ : K.toPreAbstractSimplicialComplex.faces))
      fun _ _ h ↦ Subtype.ext (singleton_injective (congrArg Subtype.val h))
  let : Fintype {v : ι // ({v} : Finset ι) ∈ K} := Fintype.ofFinite _
  let A := activeComplex K.toPreAbstractSimplicialComplex
  have hAsph : A.toPreAbstractSimplicialComplex.IsCombinatorialSphere d := by
    rw [← _root_.PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff Subtype.val_injective,
      map_val_activeComplex]
    exact hK
  let m := Fintype.card {v : ι // ({v} : Finset ι) ∈ K}
  let : LinearOrder (ULift.{v} (Fin m)) := LinearOrder.lift' ULift.down ULift.down_injective
  let eFin : {v : ι // ({v} : Finset ι) ∈ K} ≃o Fin m :=
    (monoEquivOfFin {v : ι // ({v} : Finset ι) ∈ K} rfl).symm
  let eLift : Fin m ≃o ULift.{v} (Fin m) :=
    { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  let e : {v : ι // ({v} : Finset ι) ∈ K} ≃o ULift.{v} (Fin m) := eFin.trans eLift
  let L : AbstractSimplicialComplex (ULift.{v} (Fin m)) :=
    _root_.PreAbstractSimplicialComplex.toAbstractSimplicialComplex (ULift.{v} (Fin m))
      (A.toPreAbstractSimplicialComplex.map e) fun y ↦
        _root_.PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{e.symm y}, A.singleton_mem _, by simp⟩
  have hLsph : L.toPreAbstractSimplicialComplex.IsCombinatorialSphere d := by
    change (A.toPreAbstractSimplicialComplex.map e).IsCombinatorialSphere d
    exact (_root_.PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff e.injective).mpr hAsph
  have hAL : ∀ q, A.bettiNumber 𝔽 q = L.bettiNumber 𝔽 q :=
    bettiNumber_eq_of_orderEmbedding_map e.toOrderEmbedding rfl 𝔽
  have hKA : ∀ q, A.bettiNumber 𝔽 q = K.bettiNumber 𝔽 q :=
    bettiNumber_eq_of_orderEmbedding_map (OrderEmbedding.subtype _)
      (map_val_activeComplex K.toPreAbstractSimplicialComplex) 𝔽
  intro q
  rw [← hKA q, hAL q]
  exact isHomologySphere_ulift_fin 𝔽 L hLsph q

/-- Every combinatorial `d`-sphere is a $\mathbb{Z}_2$-homology `d`-sphere. -/
theorem isZMod2HomologySphere_of_isCombinatorialSphere {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere d) :
    IsZMod2HomologySphere K d :=
  isHomologySphere_of_isCombinatorialSphere (ZMod 2) hK

/-- In a combinatorial `d`-sphere `K`, the link of every face `σ ∈ K` with `σ.card ≤ d` is an
`𝔽`-homology `(d - σ.card)`-sphere over any division ring `𝔽`. -/
theorem isHomologySphere_link_of_isCombinatorialSphere {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere d)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card ≤ d) :
    IsHomologySphere (activeComplex (K.toPreAbstractSimplicialComplex.link σ)) 𝔽 (d - σ.card) := by
  have hlink : (K.toPreAbstractSimplicialComplex.link σ).IsCombinatorialSphere (d - σ.card) :=
    hK.link_isCombinatorialSphere hσ hcard
  have hact :
      (activeComplex (K.toPreAbstractSimplicialComplex.link σ)).toPreAbstractSimplicialComplex
        |>.IsCombinatorialSphere (d - σ.card) := by
    rw [← _root_.PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff Subtype.val_injective,
      map_val_activeComplex]
    exact hlink
  exact isHomologySphere_of_isCombinatorialSphere 𝔽
    (@Subsingleton.elim
      (DecidableEq {v : ι // ({v} : Finset ι) ∈ K.toPreAbstractSimplicialComplex.link σ})
      _ inferInstance LinearOrder.toDecidableEq ▸ hact)

/-- In a combinatorial `d`-sphere `K`, the link of every face `σ ∈ K` with `σ.card ≤ d` is a
$\mathbb{Z}_2$-homology `(d - σ.card)`-sphere. -/
theorem isZMod2HomologySphere_link_of_isCombinatorialSphere {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere d)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card ≤ d) :
    IsZMod2HomologySphere (activeComplex (K.toPreAbstractSimplicialComplex.link σ))
      (d - σ.card) :=
  isHomologySphere_link_of_isCombinatorialSphere (ZMod 2) hK hσ hcard

end FromCombinatorialSphere

/-! ### 3. Unconditional manifold-to-sphere recognition base cases -/

section BaseRecognition

private lemma isCombinatorialSphere_of_card_and_erase_mem {α : Type u} [Fintype α] [DecidableEq α]
    {L : AbstractSimplicialComplex α} {k : ℕ}
    (hdim : ∀ σ ∈ L, σ.card ≤ k + 1) (hcard : Fintype.card α = k + 2)
    (herase : ∀ v : α, Finset.univ.erase v ∈ L) :
    L.toPreAbstractSimplicialComplex.IsCombinatorialSphere k := by
  suffices L.toPreAbstractSimplicialComplex =
      _root_.PreAbstractSimplicialComplex.simplexBoundary Finset.univ from
    this ▸ _root_.PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary
      (by rw [card_univ, hcard])
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_toPreAbstractSimplicialComplex, _root_.PreAbstractSimplicialComplex.mem_simplexBoundary]
  refine ⟨fun hσ ↦ ⟨(L.isRelLowerSet_faces hσ).1,
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h ↦ by
      have := hdim σ hσ; rw [h, card_univ, hcard] at this; omega⟩⟩, fun ⟨hne, hss⟩ ↦ ?_⟩
  obtain ⟨v, -, hv⟩ := exists_of_ssubset hss
  exact (L.isRelLowerSet_faces (herase v)).2
    (fun x hx ↦ mem_erase.mpr ⟨fun hxv ↦ hv (hxv ▸ hx), mem_univ x⟩) hne

/-- **Unconditional dimension-`0` recognition**: every finite combinatorial `0`-manifold that is a
$\mathbb{Z}_2$-homology `0`-sphere is a combinatorial `0`-sphere (for arbitrary finite vertex
set). -/
theorem isCombinatorialSphere_of_isCombinatorialManifold_zero {α : Type u}
    [LinearOrder α] [Finite α] {L : AbstractSimplicialComplex α}
    (hLman : L.toPreAbstractSimplicialComplex.IsCombinatorialManifold 0)
    (hLhom : IsZMod2HomologySphere L 0) :
    L.toPreAbstractSimplicialComplex.IsCombinatorialSphere 0 := by
  let : Fintype α := Fintype.ofFinite α
  have hdim : ∀ σ ∈ L, σ.card ≤ 0 + 1 := fun σ hσ ↦ hLman.isPure.card_le hσ
  have : Finite (TauCeti.SetLike.Face L) := Subtype.finite
  have he1 := L.eulerChar_eq_sum_bettiNumber (ZMod 2) hdim
  have he2 := L.eulerChar_eq_sum_faceCount (Set.toFinite _) hdim
  simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, hLhom 0, ↓reduceIte] at he1 he2
  have hf0 : L.faceCount 0 = Fintype.card α := by
    rw [faceCount_def, _root_.PreAbstractSimplicialComplex.faceCount_def,
      show {σ : Finset α | σ ∈ L.toPreAbstractSimplicialComplex ∧ σ.card = 0 + 1} =
          Set.range (fun v : α ↦ ({v} : Finset α)) from
        Set.ext fun σ ↦ ⟨fun ⟨_, hc⟩ ↦ let ⟨v, hv⟩ := card_eq_one.mp hc; ⟨v, hv.symm⟩,
          fun ⟨v, hv⟩ ↦ hv ▸ ⟨L.singleton_mem v, card_singleton v⟩⟩,
      Set.ncard_range_of_injective singleton_injective, Nat.card_eq_fintype_card]
  have hcard : Fintype.card α = 0 + 2 := by omega
  refine isCombinatorialSphere_of_card_and_erase_mem hdim hcard fun v ↦ ?_
  obtain ⟨w, hw⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_univ v), card_univ]; omega)
  exact hw ▸ L.singleton_mem w

/-- **Unconditional recognition for vertex excess `≤ 1`**: every finite combinatorial `k`-manifold
`L` with `Fintype.card α - (k + 1) ≤ 1` (at most `k + 2` vertices) that is a
$\mathbb{Z}_2$-homology `k`-sphere is a combinatorial `k`-sphere (specifically
$\partial\Delta^{k+1}$). -/
theorem isCombinatorialSphere_of_excess_le_one {α : Type u}
    [LinearOrder α] [Fintype α] {L : AbstractSimplicialComplex α} {k : ℕ}
    (hexcess : Fintype.card α - (k + 1) ≤ 1)
    (hLman : L.toPreAbstractSimplicialComplex.IsCombinatorialManifold k)
    (hLhom : IsZMod2HomologySphere L k) :
    L.toPreAbstractSimplicialComplex.IsCombinatorialSphere k := by
  cases k with
  | zero => exact isCombinatorialSphere_of_isCombinatorialManifold_zero hLman hLhom
  | succ r =>
    have hdim : ∀ σ ∈ L, σ.card ≤ r + 1 + 1 := fun σ hσ ↦ hLman.isPure.card_le hσ
    have hbetti : L.bettiNumber (ZMod 2) (r + 1) = 1 := by simpa using hLhom (r + 1)
    obtain ⟨z, hz_ker, hz_ne⟩ : ∃ z : TauCeti.OrderedSimplicialChain L (ZMod 2) (r + 1),
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) r z = 0 ∧ z ≠ 0 := by
      by_contra hall; push Not at hall
      have : Subsingleton (LinearMap.ker (L.orderedOutBoundary (ZMod 2) (r + 1))) :=
        ⟨fun a b ↦ Subtype.ext (by
          rw [hall a.val (LinearMap.mem_ker.mp a.property), hall b.val
              (LinearMap.mem_ker.mp b.property)])⟩
      have : Subsingleton (L.SimplicialHomology (ZMod 2) (r + 1)) := inferInstance
      rw [bettiNumber_def, Module.finrank_zero_of_subsingleton] at hbetti
      exact absurd hbetti (by decide)
    obtain ⟨c₀, hc₀⟩ := Finsupp.ne_iff.mp hz_ne
    have hcoface (j : Fin (r + 2)) :
        ∃ c' : L.RealizationCell (r + 1), c' ≠ c₀ ∧ (c₀.face j).val.val ⊆ c'.val.val := by
      by_contra hno; push Not at hno
      have h0 : (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) r
          (∑ c ∈ z.support, z c • Finsupp.single c (1 : ZMod 2))) (c₀.face j) = 0 := by
        simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [show (∑ c ∈ z.support, Finsupp.single c (z c)) = z from Finsupp.sum_single z, hz_ker]
        rfl
      rw [map_sum, sum_apply, Finset.sum_eq_single c₀] at h0
      · rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, smul_apply,
          smul_eq_mul, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face] at h0
        exact mul_ne_zero hc₀ (isUnit_neg_one.pow (j : ℕ)).ne_zero h0
      · intro c' _ hne
        rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, smul_apply,
          smul_eq_mul, TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset
            _ _ _ (hno c' hne), mul_zero]
      · exact fun h ↦ absurd (Finsupp.mem_support_iff.mpr hc₀) h
    have hcard : Fintype.card α = r + 1 + 2 := by
      have hle1 : r + 2 ≤ Fintype.card α := c₀.property ▸ card_le_univ c₀.val.val
      by_contra hne; have heq : Fintype.card α = r + 2 := by omega
      obtain ⟨c', hc'ne, _⟩ := hcoface 0
      exact hc'ne (RealizationCell.ext (by
        rw [eq_univ_of_card c'.val.val (c'.property.trans heq.symm),
          eq_univ_of_card c₀.val.val (c₀.property.trans heq.symm)]))
    have herase_cell (c : L.RealizationCell (r + 1)) : ∃ u : α, c.val.val =
        Finset.univ.erase u := by
      obtain ⟨u, hu⟩ := card_eq_one.mp (show (Finset.univ \ c.val.val).card = 1 by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, c.property]; omega)
      refine ⟨u, Finset.ext fun x ↦ ?_⟩
      have hx : x ∉ c.val.val ↔ x = u := iff_of_eq (by
        simpa only [mem_sdiff, mem_univ, true_and, mem_singleton] using congrArg (x ∈ ·) hu)
      simp only [mem_erase, mem_univ, and_true]; tauto
    obtain ⟨v₀, hv₀⟩ := herase_cell c₀
    refine isCombinatorialSphere_of_card_and_erase_mem hdim hcard fun v ↦ ?_
    by_cases hv : v = v₀
    · rw [hv, ← hv₀]; exact c₀.val.property
    · obtain ⟨j, -, hj⟩ := mem_image.mp (by
        rw [RealizationCell.image_vertexEmbedding (c := c₀), hv₀]
        exact mem_erase.mpr ⟨hv, mem_univ v⟩)
      obtain ⟨c', hc'ne, hsub⟩ := hcoface j; obtain ⟨u, hu⟩ := herase_cell c'
      have hu_not : u ∉ (c₀.face j).val.val := fun h ↦ (mem_erase.mp (hu ▸ hsub h)).1 rfl
      rw [RealizationCell.face_val, hj, hv₀] at hu_not
      have huv : u = v ∨ u = v₀ := by
        by_contra h; push Not at h
        exact hu_not (mem_erase.mpr ⟨h.1, mem_erase.mpr ⟨h.2, mem_univ u⟩⟩)
      rcases huv with rfl | rfl
      · exact hu ▸ c'.val.property
      · exact absurd (RealizationCell.ext (hu.trans hv₀.symm)) hc'ne

end BaseRecognition

/-! ### 4. Inductive PL-sphereness criteria on closed weak pseudomanifolds -/

section PLSphereness

/-- **Inductive PL-sphereness criterion (sufficient direction)**: given a vertex-excess bound `p`
at which every finite combinatorial `k`-manifold with `Fintype.card α - (k + 1) ≤ p` that is a
$\mathbb{Z}_2$-homology `k`-sphere is a combinatorial `k`-sphere, a finite closed weak
`(n - 1)`-pseudomanifold `K` (`2 ≤ n`) with `Fintype.card ι - n ≤ p` is a combinatorial
`(n - 1)`-sphere whenever `K` and the active-vertex links of faces `σ ∈ K` (`σ.card ≤ n - 2`)
are $\mathbb{Z}_2$-homology spheres. -/
theorem isCombinatorialSphere_of_forall_link_isZMod2HomologySphere {ι : Type u}
    [LinearOrder ι] [Fintype ι] {K : AbstractSimplicialComplex ι} {n p : ℕ} (hn : 2 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold (n - 1))
    (hexcess : Fintype.card ι - n ≤ p) (hKhom : IsZMod2HomologySphere K (n - 1))
    (hlinks : ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ n - 2 →
      IsZMod2HomologySphere (activeComplex (K.toPreAbstractSimplicialComplex.link σ))
        (n - 1 - σ.card))
    (hrec : ∀ {α : Type u} [LinearOrder α] [Fintype α] (L : AbstractSimplicialComplex α) (k : ℕ),
      Fintype.card α - (k + 1) ≤ p →
      L.toPreAbstractSimplicialComplex.IsCombinatorialManifold k →
      IsZMod2HomologySphere L k →
      L.toPreAbstractSimplicialComplex.IsCombinatorialSphere k) :
    K.toPreAbstractSimplicialComplex.IsCombinatorialSphere (n - 1) := by
  have hind : ∀ (r : ℕ) (σ : Finset ι), σ ∈ K → σ.card + r = n - 1 →
      (K.toPreAbstractSimplicialComplex.link σ).IsCombinatorialSphere r := by
    intro r; induction r with
    | zero =>
      intro σ hσ hcard
      exact link_ridge_isCombinatorialSphere_zero hK
        (_root_.PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hσ, by omega⟩)
    | succ r ih =>
      intro σ hσ hcard
      set M := K.toPreAbstractSimplicialComplex.link σ
      set L := activeComplex M
      let : Fintype {v : ι // ({v} : Finset ι) ∈ M} := Fintype.ofFinite _
      have hLman : L.toPreAbstractSimplicialComplex.IsCombinatorialManifold (r + 1) := by
        refine _root_.PreAbstractSimplicialComplex.isCombinatorialManifold_succ_iff.mpr fun v _ ↦
          Or.inl ?_
        obtain ⟨-, hdisj, hunion⟩ :=
            _root_.PreAbstractSimplicialComplex.mem_link_nonempty.mp v.property
        have hih := ih (insert v.val σ) (by rwa [← singleton_union])
          (by rw [card_insert_of_notMem (disjoint_singleton_left.mp hdisj)]; omega)
        rw [← _root_.PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff
            Subtype.val_injective,
          _root_.PreAbstractSimplicialComplex.map_link _ Subtype.val_injective,
          map_val_activeComplex, image_singleton,
          _root_.PreAbstractSimplicialComplex.link_link hdisj.symm, union_singleton]
        exact hih
      have hLexcess : Fintype.card {v : ι // ({v} : Finset ι) ∈ M} - (r + 1 + 1) ≤ p := by
        let emb : {v : ι // ({v} : Finset ι) ∈ M} → (σᶜ : Finset ι) := fun v ↦
          ⟨v.val, mem_compl.mpr (disjoint_singleton_left.mp
            (_root_.PreAbstractSimplicialComplex.mem_link_nonempty.mp v.property).2.1)⟩
        have hle := Fintype.card_le_of_injective emb
          (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : (σᶜ : Finset ι) → ι) h))
        rw [Fintype.card_coe] at hle; have := card_add_card_compl σ; omega
      have hLhom : IsZMod2HomologySphere L (r + 1) := by
        have h := hlinks hσ (by omega); rwa [show n - 1 - σ.card = r + 1 by omega] at h
      have hLsph := hrec L (r + 1) hLexcess
        (@Subsingleton.elim (DecidableEq {v : ι // ({v} : Finset ι) ∈ M})
          _ inferInstance LinearOrder.toDecidableEq ▸ hLman) hLhom
      have hLsph' : @_root_.PreAbstractSimplicialComplex.IsCombinatorialSphere
          {v : ι // ({v} : Finset ι) ∈ M} inferInstance
          (activeComplex M).toPreAbstractSimplicialComplex (r + 1) :=
        @Subsingleton.elim (DecidableEq {v : ι // ({v} : Finset ι) ∈ M})
          _ LinearOrder.toDecidableEq inferInstance ▸ hLsph
      rw [← map_val_activeComplex M,
        _root_.PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff Subtype.val_injective]
      exact hLsph'
  have hKman : K.toPreAbstractSimplicialComplex.IsCombinatorialManifold (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega,
      _root_.PreAbstractSimplicialComplex.isCombinatorialManifold_succ_iff]
    intro v _
    exact Or.inl (hind (n - 2) {v} (K.singleton_mem v) (by rw [card_singleton]; omega))
  exact hrec K (n - 1) (by rwa [show n - 1 + 1 = n by omega]) hKman hKhom

/-- **PL-sphereness characterization at vertex-excess bound `p`**: given a vertex-excess bound `p`
at which every finite combinatorial `k`-manifold with `Fintype.card α - (k + 1) ≤ p` that is a
$\mathbb{Z}_2$-homology `k`-sphere is a combinatorial `k`-sphere, a finite closed weak
`(n - 1)`-pseudomanifold `K` (`2 ≤ n`) with `Fintype.card ι - n ≤ p` is a combinatorial
`(n - 1)`-sphere if and only if `K` and the active-vertex link of every face `σ ∈ K`
(`σ.card ≤ n - 1`) are $\mathbb{Z}_2$-homology spheres. -/
theorem isCombinatorialSphere_iff_forall_link_isZMod2HomologySphere {ι : Type u}
    [LinearOrder ι] [Fintype ι] {K : AbstractSimplicialComplex ι} {n p : ℕ} (hn : 2 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold (n - 1))
    (hexcess : Fintype.card ι - n ≤ p)
    (hrec : ∀ {α : Type u} [LinearOrder α] [Fintype α] (L : AbstractSimplicialComplex α) (k : ℕ),
      Fintype.card α - (k + 1) ≤ p →
      L.toPreAbstractSimplicialComplex.IsCombinatorialManifold k →
      IsZMod2HomologySphere L k →
      L.toPreAbstractSimplicialComplex.IsCombinatorialSphere k) :
    K.toPreAbstractSimplicialComplex.IsCombinatorialSphere (n - 1) ↔
      IsZMod2HomologySphere K (n - 1) ∧
        ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ n - 1 →
          IsZMod2HomologySphere (activeComplex (K.toPreAbstractSimplicialComplex.link σ))
            (n - 1 - σ.card) :=
  ⟨fun hKsph ↦ ⟨isZMod2HomologySphere_of_isCombinatorialSphere hKsph,
      fun _ hσ hcard ↦ isZMod2HomologySphere_link_of_isCombinatorialSphere hKsph hσ hcard⟩,
   fun ⟨hKhom, hlinks⟩ ↦ isCombinatorialSphere_of_forall_link_isZMod2HomologySphere hn hK hexcess
      hKhom (fun _ hσ hcard ↦ hlinks hσ (by omega)) hrec⟩

/-- **Unconditional PL-sphereness characterization for vertex excess `≤ 1`**: a finite closed weak
`(n - 1)`-pseudomanifold `K` (`2 ≤ n`) with `Fintype.card ι - n ≤ 1` is a combinatorial
`(n - 1)`-sphere if and only if `K` and the active-vertex link of every face `σ ∈ K`
(`σ.card ≤ n - 1`) are $\mathbb{Z}_2$-homology spheres. -/
theorem isCombinatorialSphere_iff_forall_link_excess_le_one
    {ι : Type u} [LinearOrder ι] [Fintype ι] {K : AbstractSimplicialComplex ι} {n : ℕ} (hn : 2 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold (n - 1))
    (hexcess : Fintype.card ι - n ≤ 1) :
    K.toPreAbstractSimplicialComplex.IsCombinatorialSphere (n - 1) ↔
      IsZMod2HomologySphere K (n - 1) ∧
        ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ n - 1 →
          IsZMod2HomologySphere (activeComplex (K.toPreAbstractSimplicialComplex.link σ))
            (n - 1 - σ.card) :=
  isCombinatorialSphere_iff_forall_link_isZMod2HomologySphere hn hK hexcess
    fun _ _ hle hLman hLhom ↦
      isCombinatorialSphere_of_excess_le_one hle hLman hLhom

end PLSphereness

/-! ### 5. Concrete positive and negative examples on `Fin 3` -/

section Examples

/-- The hollow triangle `S¹₃ = standardSuccSimplexBoundary 1` on `Fin 3` is an `𝔽`-homology
`1`-sphere over every division ring `𝔽`. -/
theorem isHomologySphere_standardSuccSimplexBoundary_one (𝔽 : Type v) [DivisionRing 𝔽] :
    IsHomologySphere (standardSuccSimplexBoundary 1) 𝔽 1 :=
  isHomologySphere_of_isCombinatorialSphere 𝔽 (by
    rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
    exact _root_.PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary (by decide))

/-- The filled triangle `Δ²₃ = ⊤` on `Fin 3` is not an `𝔽`-homology `1`-sphere over any division
ring `𝔽`. -/
theorem not_isHomologySphere_top_fin_three (𝔽 : Type v) [DivisionRing 𝔽] :
    ¬ IsHomologySphere (⊤ : AbstractSimplicialComplex (Fin 3)) 𝔽 1 := fun h ↦ by
  have h1 := h 1
  rw [bettiNumber_top_fin_three_one 𝔽] at h1
  simp at h1

/-- `standardSuccSimplexBoundary 1` on `Fin 3` satisfies the vertex-excess-`≤ 1` manifold
recognition hypotheses, recovering that it is a combinatorial `1`-sphere. -/
theorem isCombinatorialSphere_standardSuccSimplexBoundary_one :
    (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex.IsCombinatorialSphere 1 := by
  have hman : (standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex.IsCombinatorialManifold
      1 := by
    rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
    exact (_root_.PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary
      (by decide)).isCombinatorialManifold
  exact isCombinatorialSphere_of_excess_le_one (by decide) hman
    (isHomologySphere_standardSuccSimplexBoundary_one (ZMod 2))

/-- The filled triangle `Δ²₃ = ⊤` on `Fin 3` is not a combinatorial `1`-manifold (and hence not a
combinatorial `1`-sphere). -/
theorem not_isCombinatorialManifold_top_fin_three :
    ¬ (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.IsCombinatorialManifold
      1 := fun h ↦ by
  have hle := h.isPure.card_le (mem_toPreAbstractSimplicialComplex.mpr
    (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty))
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

end Examples

end PaperLib.AbstractSimplicialComplex
