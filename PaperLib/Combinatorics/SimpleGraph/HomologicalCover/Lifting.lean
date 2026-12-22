module

public import PaperLib.Combinatorics.SimpleGraph.HomologicalCover.Basic
public import PaperLib.Combinatorics.SurfaceEmbedding.Iso
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Automorphism Lifting, Stabilizer Rigidity, and Involution Lifting on Homological Covers

This module develops the canonical automorphism-lifting theory on the homological `ZMod m`-cover
`SimpleGraph.homologicalCover` following Malnič, Marušič, and Potočnik (2004, Section 6):
pushforward of skew-symmetric `1`-chains along graph isomorphisms, lifted automorphisms and deck
transformations, the lifted subgroup `SimpleGraph.homologicalCoverLiftSubgroup` and its surjective
projection homomorphism `SimpleGraph.homologicalCoverProjHom`, preservation of vertex-transitivity,
the vertex-stabilizer isomorphism `SimpleGraph.homologicalCoverStabilizerMulEquiv` and local
neighborhood equivariance, odd-modulus involution lifting and subgroup-generation lifting, and
concrete positive and hypothesis-sharpness witnesses on `K_3`, `pathGraph 3`, and `cycleGraph 4`.

## Main declarations

* **Skew-chain pushforward**:
  `SimpleGraph.skewChainMap`, `SimpleGraph.skewChainMap_apply`, `SimpleGraph.skewChainMap_symm`,
  `SimpleGraph.skewChainMap_one`, `SimpleGraph.skewChainMap_mul`,
  `SimpleGraph.skewChainMap_dartSkewChain`, `SimpleGraph.skewBoundary_skewChainMap`,
  `SimpleGraph.skewBoundary_skewChainMap_eq_sub_single`.
* **Lifted automorphisms, deck transformations, and lifted subgroup**:
  `SimpleGraph.homologicalCoverLiftIso`, `SimpleGraph.homologicalCoverProj_liftIso`,
  `SimpleGraph.homologicalCoverLiftIso_one`, `SimpleGraph.homologicalCoverLiftIso_mul`,
  `SimpleGraph.homologicalCoverLiftIso_inv`, `SimpleGraph.homologicalCoverDeckIso`,
  `SimpleGraph.homologicalCoverLiftSubgroup`, `SimpleGraph.exists_deckIso_eq_of_proj_eq`,
  `SimpleGraph.isPretransitive_homologicalCoverLiftSubgroup`.
* **Projection homomorphism, stabilizer isomorphism, and local equivariance**:
  `SimpleGraph.homologicalCoverProj_surjective`, `SimpleGraph.homologicalCoverProjHom`,
  `SimpleGraph.homologicalCoverProj_smul`, `SimpleGraph.homologicalCoverProjHom_surjective`,
  `SimpleGraph.mem_ker_homologicalCoverProjHom_iff`,
  `SimpleGraph.homologicalCoverStabilizerMulEquiv`,
  `SimpleGraph.homologicalCoverNeighborEquiv_stabilizer_apply`.
* **Odd-modulus involution lifting and subgroup generation**:
  `SimpleGraph.exists_involution_lift_of_odd`, `SimpleGraph.mem_comap_homologicalCoverProjHom_iff`,
  `SimpleGraph.sup_zpowers_lift_eq_top`,
  `SimpleGraph.sup_zpowers_lift_eq_top_of_mem_or_mul_inv_mem`.
* **Concrete positive and sharpness witnesses**:
  `SimpleGraph.card_homologicalCoverVert_completeGraph_fin_three_three`,
  `SimpleGraph.connected_homologicalCover_completeGraph_fin_three_three`,
  `SimpleGraph.isRegularOfDegree_homologicalCover_completeGraph_fin_three_three`,
  `SimpleGraph.isPretransitive_homologicalCover_completeGraph_fin_three_three`,
  `SimpleGraph.exists_nontrivial_involution_lift_completeGraph_fin_three_three`,
  `SimpleGraph.IsTree.card_homologicalCoverVert`,
  `SimpleGraph.card_homologicalCoverVert_pathGraph_three`,
  `SimpleGraph.cycleGraphFourAntipode`,
  `SimpleGraph.not_exists_involution_lift_cycleGraph_four_two`.

## References

* Đorđe Mitrović, Gabriel Verret, *On transitive permutation groups with exponential graph
  growth*, arXiv:2508.12588 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Pushforward of Skew-Symmetric 1-Chains Along Graph Isomorphisms -/

section SkewChainPushforward

variable {V W U : Type*} {Γ : SimpleGraph V} {Γ' : SimpleGraph W} {Γ'' : SimpleGraph U}

/-- Pushforward additive equivalence on skew-symmetric `1`-chains induced by a graph isomorphism
`g : Γ ≃g Γ'`, defined by `(skewChainMap g c) d = c (g.symm.mapDart d)`. -/
def skewChainMap {R : Type*} [AddCommGroup R] (g : Γ ≃g Γ') :
    SkewChain Γ R ≃+ SkewChain Γ' R where
  toFun c :=
    ⟨fun d ↦ (c : Γ.Dart → R) (g.symm.mapDart d), fun d ↦ by
      dsimp only
      rw [Iso.mapDart_symm_dart, skewChain_apply_symm]⟩
  invFun c :=
    ⟨fun d ↦ (c : Γ'.Dart → R) (g.mapDart d), fun d ↦ by
      dsimp only
      rw [Iso.mapDart_symm_dart, skewChain_apply_symm]⟩
  left_inv c := by
    ext d
    change (c : Γ.Dart → R) (g.symm.mapDart (g.mapDart d)) = (c : Γ.Dart → R) d
    rw [← Iso.mapDart_symm, g.mapDart.symm_apply_apply]
  right_inv c := by
    ext d
    change (c : Γ'.Dart → R) (g.mapDart (g.symm.mapDart d)) = (c : Γ'.Dart → R) d
    rw [← Iso.mapDart_symm, g.mapDart.apply_symm_apply]
  map_add' _ _ := rfl

/-- Definitional expansion of `SimpleGraph.skewChainMap`. -/
lemma skewChainMap_def {R : Type*} [AddCommGroup R] (g : Γ ≃g Γ') (c : SkewChain Γ R)
    (d : Γ'.Dart) :
    (skewChainMap g c : Γ'.Dart → R) d = (c : Γ.Dart → R) (g.symm.mapDart d) := rfl

@[simp, grind =]
lemma skewChainMap_apply {R : Type*} [AddCommGroup R] (g : Γ ≃g Γ') (c : SkewChain Γ R)
    (d : Γ'.Dart) :
    (skewChainMap g c : Γ'.Dart → R) d = (c : Γ.Dart → R) (g.symm.mapDart d) := rfl

/-- The inverse of `skewChainMap g` is `skewChainMap g.symm`. -/
@[simp, grind =]
theorem skewChainMap_symm {R : Type*} [AddCommGroup R] (g : Γ ≃g Γ') :
    (skewChainMap g : SkewChain Γ R ≃+ SkewChain Γ' R).symm = skewChainMap g.symm := rfl

/-- Pushforward along the identity isomorphism `Iso.refl` is the identity additive equivalence. -/
@[simp]
theorem skewChainMap_refl {R : Type*} [AddCommGroup R] :
    skewChainMap (Iso.refl : Γ ≃g Γ) = AddEquiv.refl (SkewChain Γ R) := by
  ext c d
  simp

/-- Pushforward along `1 : Γ ≃g Γ` is the identity additive equivalence. -/
@[simp]
theorem skewChainMap_one {R : Type*} [AddCommGroup R] :
    skewChainMap (1 : Γ ≃g Γ) = AddEquiv.refl (SkewChain Γ R) :=
  skewChainMap_refl

/-- Pushforward of `1`-chains along a composition `g₁.trans g₂`. -/
theorem skewChainMap_trans {R : Type*} [AddCommGroup R] (g₁ : Γ ≃g Γ') (g₂ : Γ' ≃g Γ'') :
    skewChainMap (g₁.trans g₂) =
      (skewChainMap g₁ : SkewChain Γ R ≃+ SkewChain Γ' R).trans (skewChainMap g₂) := by
  ext c d
  simp only [skewChainMap_apply, AddEquiv.trans_apply]
  refine congrArg (c : Γ.Dart → R) (Dart.ext _ _ ?_)
  rfl

/-- Functoriality of `skewChainMap` with respect to group multiplication on `Γ ≃g Γ`:
`skewChainMap (g₁ * g₂) c = skewChainMap g₁ (skewChainMap g₂ c)`. -/
theorem skewChainMap_mul {R : Type*} [AddCommGroup R] (g₁ g₂ : Γ ≃g Γ) (c : SkewChain Γ R) :
    skewChainMap (g₁ * g₂) c = skewChainMap g₁ (skewChainMap g₂ c) := by
  change skewChainMap (g₂.trans g₁) c = _
  rw [skewChainMap_trans]
  rfl

@[simp]
lemma skewChainMap_skewChainScale {R : Type*} [CommRing R] (g : Γ ≃g Γ') (r : R)
    (c : SkewChain Γ R) :
    skewChainMap g (skewChainScale r c) = skewChainScale r (skewChainMap g c) := by
  ext d
  simp

/-- Pushforward sends the elementary dart chain of `d` to the elementary dart chain of
`g.mapDart d`. -/
@[simp, grind =]
theorem skewChainMap_dartSkewChain [DecidableEq V] [DecidableEq W] {R : Type*}
    [AddCommGroupWithOne R] (g : Γ ≃g Γ') (d : Γ.Dart) :
    skewChainMap g (dartSkewChain Γ R d) = dartSkewChain Γ' R (g.mapDart d) := by
  ext d'
  simp only [skewChainMap_apply, dartSkewChain_apply]
  have h₁ : (g.symm.mapDart d' = d) ↔ (d' = g.mapDart d) :=
    ⟨fun h ↦ by rw [← h]; exact (g.mapDart.apply_symm_apply d').symm,
      fun h ↦ by rw [h]; exact g.mapDart.symm_apply_apply d⟩
  have h₂ : (g.symm.mapDart d' = d.symm) ↔ (d' = (g.mapDart d).symm) := by
    rw [← Iso.mapDart_symm_dart g d]
    exact ⟨fun h ↦ by rw [← h]; exact (g.mapDart.apply_symm_apply d').symm,
      fun h ↦ by rw [h]; exact g.mapDart.symm_apply_apply d.symm⟩
  simp only [h₁, h₂]

/-- Equivariance of `skewBoundary` under `skewChainMap`:
`skewBoundary Γ' R (skewChainMap g c) x = skewBoundary Γ R c (g.symm x)`. -/
@[simp, grind =]
theorem skewBoundary_skewChainMap [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel Γ'.Adj] {R : Type*} [AddCommGroup R]
    (g : Γ ≃g Γ') (c : SkewChain Γ R) (x : W) :
    skewBoundary Γ' R (skewChainMap g c) x = skewBoundary Γ R c (g.symm x) := by
  rw [skewBoundary_apply, skewBoundary_apply]
  refine Finset.sum_bij (fun d _ ↦ g.symm.mapDart d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [Iso.mapDart_snd, hd]
  · intro d₁ _ d₂ _ h
    exact g.symm.mapDart.injective h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    refine ⟨g.mapDart d, ?_, g.mapDart.symm_apply_apply d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Iso.mapDart_snd]
    rw [hd, g.apply_symm_apply]
  · intro _ _
    rfl

/-- If `c` has boundary `Pi.single u 1 - Pi.single v 1`, then `skewChainMap g c` has boundary
`Pi.single (g u) 1 - Pi.single (g v) 1`. -/
theorem skewBoundary_skewChainMap_eq_sub_single [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj]
    [Fintype W] [DecidableEq W] [DecidableRel Γ'.Adj] {R : Type*} [AddCommGroupWithOne R]
    (g : Γ ≃g Γ') {c : SkewChain Γ R} {u v : V}
    (hc : skewBoundary Γ R c = Pi.single u 1 - Pi.single v 1) :
    skewBoundary Γ' R (skewChainMap g c) = Pi.single (g u) 1 - Pi.single (g v) 1 := by
  ext x
  rw [skewBoundary_skewChainMap, hc]
  simp only [Pi.sub_apply, Pi.single_apply]
  have hu : (g.symm x = u) ↔ (x = g u) :=
    ⟨fun h ↦ by rw [← h, g.apply_symm_apply], fun h ↦ by rw [h, g.symm_apply_apply]⟩
  have hv : (g.symm x = v) ↔ (x = g v) :=
    ⟨fun h ↦ by rw [← h, g.apply_symm_apply], fun h ↦ by rw [h, g.symm_apply_apply]⟩
  simp only [hu, hv]

end SkewChainPushforward

/-! ### 2. Lifted Automorphisms, Deck Transformations, and Lifted Subgroup -/

section AutomorphismLifting

variable {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
  (m : ℕ) (v₀ : V)

/-- Boundary formula for `-skewChainMap g.symm t` when `t` has boundary
`Pi.single (g v₀) 1 - Pi.single v₀ 1`. -/
theorem neg_skewChainMap_symm_boundary {g : Γ ≃g Γ} {t : SkewChain Γ (ZMod m)}
    (ht : skewBoundary Γ (ZMod m) t = Pi.single (g v₀) 1 - Pi.single v₀ 1) :
    skewBoundary Γ (ZMod m) (-skewChainMap g.symm t) =
      Pi.single (g.symm v₀) 1 - Pi.single v₀ 1 := by
  rw [map_neg, skewBoundary_skewChainMap_eq_sub_single g.symm ht, g.symm_apply_apply, neg_sub]

/-- Canonical lift of a base automorphism `g : Γ ≃g Γ` and a chain `t : SkewChain Γ (ZMod m)`
satisfying `skewBoundary t = Pi.single (g v₀) 1 - Pi.single v₀ 1` to an automorphism of
`Γ.homologicalCover m v₀`, acting by `(u, a) ↦ (g u, skewChainMap g a + t)`. -/
def homologicalCoverLiftIso (g : Γ ≃g Γ) (t : SkewChain Γ (ZMod m))
    (ht : skewBoundary Γ (ZMod m) t = Pi.single (g v₀) 1 - Pi.single v₀ 1) :
    Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀ where
  toFun p :=
    ⟨(g p.val.1, skewChainMap g p.val.2 + t), by
      rw [map_add, skewBoundary_skewChainMap_eq_sub_single g p.skewBoundary_snd, ht]
      abel⟩
  invFun p :=
    ⟨(g.symm p.val.1, skewChainMap g.symm p.val.2 + -skewChainMap g.symm t), by
      rw [map_add, skewBoundary_skewChainMap_eq_sub_single g.symm p.skewBoundary_snd,
        neg_skewChainMap_symm_boundary Γ m v₀ ht]
      abel⟩
  left_inv p := by
    refine HomologicalCoverVert.ext (g.symm_apply_apply p.val.1) ?_
    change skewChainMap g.symm (skewChainMap g p.val.2 + t) + -skewChainMap g.symm t = p.val.2
    rw [map_add, add_neg_cancel_right, ← skewChainMap_symm,
      (skewChainMap g).symm_apply_apply]
  right_inv p := by
    refine HomologicalCoverVert.ext (g.apply_symm_apply p.val.1) ?_
    change skewChainMap g (skewChainMap g.symm p.val.2 + -skewChainMap g.symm t) + t = p.val.2
    rw [map_add, map_neg, ← skewChainMap_symm, (skewChainMap g).apply_symm_apply,
      (skewChainMap g).apply_symm_apply, neg_add_cancel_right]
  map_rel_iff' {p q} := by
    rw [homologicalCover_adj, homologicalCover_adj]
    refine ⟨fun ⟨hadj', hq'⟩ ↦ ?_, fun ⟨hadj, hq⟩ ↦ ?_⟩
    · have hadj : Γ.Adj p.val.1 q.val.1 := g.map_adj_iff.mp hadj'
      refine ⟨hadj, ?_⟩
      change skewChainMap g q.val.2 + t =
        (skewChainMap g p.val.2 + t) +
          dartSkewChain Γ (ZMod m) ⟨(g p.val.1, g q.val.1), hadj'⟩ at hq'
      have hdart : (⟨(g p.val.1, g q.val.1), hadj'⟩ : Γ.Dart) =
          g.mapDart ⟨(p.val.1, q.val.1), hadj⟩ := rfl
      rw [hdart, ← skewChainMap_dartSkewChain] at hq'
      have hsum : skewChainMap g q.val.2 =
          skewChainMap g (p.val.2 + dartSkewChain Γ (ZMod m) ⟨(p.val.1, q.val.1), hadj⟩) := by
        rw [map_add]
        exact add_right_cancel (by simpa [add_assoc, add_comm t] using hq')
      exact (skewChainMap g).injective hsum
    · refine ⟨g.map_adj_iff.mpr hadj, ?_⟩
      change skewChainMap g q.val.2 + t =
        (skewChainMap g p.val.2 + t) +
          dartSkewChain Γ (ZMod m) ⟨(g p.val.1, g q.val.1), g.map_adj_iff.mpr hadj⟩
      have hdart : (⟨(g p.val.1, g q.val.1), g.map_adj_iff.mpr hadj⟩ : Γ.Dart) =
          g.mapDart ⟨(p.val.1, q.val.1), hadj⟩ := rfl
      rw [hdart, ← skewChainMap_dartSkewChain, hq, map_add]
      abel

@[simp]
lemma homologicalCoverLiftIso_fst (g : Γ ≃g Γ) (t : SkewChain Γ (ZMod m))
    (ht : skewBoundary Γ (ZMod m) t = Pi.single (g v₀) 1 - Pi.single v₀ 1)
    (p : Γ.HomologicalCoverVert m v₀) :
    (Γ.homologicalCoverLiftIso m v₀ g t ht p).val.1 = g p.val.1 := rfl

@[simp]
lemma homologicalCoverLiftIso_snd (g : Γ ≃g Γ) (t : SkewChain Γ (ZMod m))
    (ht : skewBoundary Γ (ZMod m) t = Pi.single (g v₀) 1 - Pi.single v₀ 1)
    (p : Γ.HomologicalCoverVert m v₀) :
    (Γ.homologicalCoverLiftIso m v₀ g t ht p).val.2 = skewChainMap g p.val.2 + t := rfl

/-- `homologicalCoverLiftIso g t ht` projects to `g` along `homologicalCoverProj`. -/
@[simp, grind =]
theorem homologicalCoverProj_liftIso (g : Γ ≃g Γ) (t : SkewChain Γ (ZMod m))
    (ht : skewBoundary Γ (ZMod m) t = Pi.single (g v₀) 1 - Pi.single v₀ 1)
    (p : Γ.HomologicalCoverVert m v₀) :
    Γ.homologicalCoverProj m v₀ (Γ.homologicalCoverLiftIso m v₀ g t ht p) =
      g (Γ.homologicalCoverProj m v₀ p) := rfl

/-- Lifting `1 : Γ ≃g Γ` with zero chain yields `1`. -/
@[simp]
theorem homologicalCoverLiftIso_one :
    Γ.homologicalCoverLiftIso m v₀ 1 0 (by simp) = 1 := by
  ext p : 1
  exact HomologicalCoverVert.ext rfl (by simp)

/-- Twisted cocycle multiplication law for lifted automorphisms:
`(g₁, t₁) * (g₂, t₂) = (g₁ * g₂, skewChainMap g₁ t₂ + t₁)`. -/
theorem homologicalCoverLiftIso_mul (g₁ g₂ : Γ ≃g Γ) (t₁ t₂ : SkewChain Γ (ZMod m))
    (ht₁ : skewBoundary Γ (ZMod m) t₁ = Pi.single (g₁ v₀) 1 - Pi.single v₀ 1)
    (ht₂ : skewBoundary Γ (ZMod m) t₂ = Pi.single (g₂ v₀) 1 - Pi.single v₀ 1) :
    Γ.homologicalCoverLiftIso m v₀ g₁ t₁ ht₁ * Γ.homologicalCoverLiftIso m v₀ g₂ t₂ ht₂ =
      Γ.homologicalCoverLiftIso m v₀ (g₁ * g₂) (skewChainMap g₁ t₂ + t₁) (by
        rw [map_add, skewBoundary_skewChainMap_eq_sub_single g₁ ht₂, ht₁]
        change (Pi.single ((g₁ * g₂) v₀) 1 - Pi.single (g₁ v₀) 1) +
          (Pi.single (g₁ v₀) 1 - Pi.single v₀ 1) = _
        abel) := by
  ext p : 1
  refine HomologicalCoverVert.ext rfl ?_
  change skewChainMap g₁ (skewChainMap g₂ p.val.2 + t₂) + t₁ =
    skewChainMap (g₁ * g₂) p.val.2 + (skewChainMap g₁ t₂ + t₁)
  rw [map_add, skewChainMap_mul, add_assoc]

/-- Inversion law for lifted automorphisms:
`(g, t)⁻¹ = (g⁻¹, -skewChainMap g⁻¹ t)`. -/
theorem homologicalCoverLiftIso_inv (g : Γ ≃g Γ) (t : SkewChain Γ (ZMod m))
    (ht : skewBoundary Γ (ZMod m) t = Pi.single (g v₀) 1 - Pi.single v₀ 1) :
    (Γ.homologicalCoverLiftIso m v₀ g t ht)⁻¹ =
      Γ.homologicalCoverLiftIso m v₀ g⁻¹ (-skewChainMap g⁻¹ t)
        (neg_skewChainMap_symm_boundary Γ m v₀ ht) := by
  ext p : 1
  exact HomologicalCoverVert.ext rfl rfl

/-- Deck transformation associated to a cycle `c ∈ (skewBoundary Γ (ZMod m)).ker`, translating
chain coordinates by `c` while fixing base projections. -/
def homologicalCoverDeckIso (c : (skewBoundary Γ (ZMod m)).ker) :
    Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀ :=
  Γ.homologicalCoverLiftIso m v₀ 1 c.val (by simp [AddMonoidHom.mem_ker.mp c.property])

@[simp]
lemma homologicalCoverDeckIso_fst (c : (skewBoundary Γ (ZMod m)).ker)
    (p : Γ.HomologicalCoverVert m v₀) :
    (Γ.homologicalCoverDeckIso m v₀ c p).val.1 = p.val.1 := rfl

@[simp]
lemma homologicalCoverDeckIso_snd (c : (skewBoundary Γ (ZMod m)).ker)
    (p : Γ.HomologicalCoverVert m v₀) :
    (Γ.homologicalCoverDeckIso m v₀ c p).val.2 = p.val.2 + c.val := by
  change skewChainMap (1 : Γ ≃g Γ) p.val.2 + c.val = p.val.2 + c.val
  simp

@[simp]
lemma homologicalCoverProj_deckIso (c : (skewBoundary Γ (ZMod m)).ker)
    (p : Γ.HomologicalCoverVert m v₀) :
    Γ.homologicalCoverProj m v₀ (Γ.homologicalCoverDeckIso m v₀ c p) =
      Γ.homologicalCoverProj m v₀ p := rfl

/-- Deck transformations act transitively on every fibre of `homologicalCoverProj`. -/
theorem exists_deckIso_eq_of_proj_eq {p q : Γ.HomologicalCoverVert m v₀}
    (hproj : Γ.homologicalCoverProj m v₀ p = Γ.homologicalCoverProj m v₀ q) :
    ∃ c : (skewBoundary Γ (ZMod m)).ker, Γ.homologicalCoverDeckIso m v₀ c p = q := by
  have hpq : p.val.1 = q.val.1 := hproj
  refine ⟨⟨q.val.2 - p.val.2, ?_⟩, ?_⟩
  · rw [AddMonoidHom.mem_ker, map_sub, q.skewBoundary_snd, p.skewBoundary_snd, hpq, sub_self]
  · refine HomologicalCoverVert.ext hpq ?_
    rw [homologicalCoverDeckIso_snd, add_sub_cancel]

/-- The subgroup of `Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀` consisting of all
lifted automorphisms `homologicalCoverLiftIso g.1 t ht` with `g ∈ G`. -/
def homologicalCoverLiftSubgroup (G : Subgroup (Γ ≃g Γ)) :
    Subgroup (Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) where
  carrier := { φ | ∃ (g : G) (t : SkewChain Γ (ZMod m))
    (ht : skewBoundary Γ (ZMod m) t = Pi.single (g.val v₀) 1 - Pi.single v₀ 1),
    φ = Γ.homologicalCoverLiftIso m v₀ g.val t ht }
  one_mem' := ⟨1, 0, by simp, (Γ.homologicalCoverLiftIso_one m v₀).symm⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, t₁, ht₁, rfl⟩ ⟨g₂, t₂, ht₂, rfl⟩
    exact ⟨g₁ * g₂, skewChainMap g₁.val t₂ + t₁, _,
      Γ.homologicalCoverLiftIso_mul m v₀ g₁.val g₂.val t₁ t₂ ht₁ ht₂⟩
  inv_mem' := by
    rintro _ ⟨g, t, ht, rfl⟩
    exact ⟨g⁻¹, -skewChainMap g⁻¹.val t, _, Γ.homologicalCoverLiftIso_inv m v₀ g.val t ht⟩

/-- Every deck transformation belongs to `homologicalCoverLiftSubgroup G`. -/
theorem homologicalCoverDeckIso_mem_liftSubgroup (G : Subgroup (Γ ≃g Γ))
    (c : (skewBoundary Γ (ZMod m)).ker) :
    Γ.homologicalCoverDeckIso m v₀ c ∈ Γ.homologicalCoverLiftSubgroup m v₀ G :=
  ⟨1, c.val, by simp [AddMonoidHom.mem_ker.mp c.property], rfl⟩

/-- If `G` acts pretransitively on `V`, then `Γ.homologicalCoverLiftSubgroup m v₀ G` acts
pretransitively on `Γ.HomologicalCoverVert m v₀`. -/
theorem isPretransitive_homologicalCoverLiftSubgroup (G : Subgroup (Γ ≃g Γ))
    [MulAction.IsPretransitive G V] :
    MulAction.IsPretransitive (Γ.homologicalCoverLiftSubgroup m v₀ G)
      (Γ.HomologicalCoverVert m v₀) := by
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G p.val.1 q.val.1
  have hgu : g.val p.val.1 = q.val.1 := hg
  let t : SkewChain Γ (ZMod m) := q.val.2 - skewChainMap g.val p.val.2
  have ht : skewBoundary Γ (ZMod m) t = Pi.single (g.val v₀) 1 - Pi.single v₀ 1 := by
    rw [map_sub, q.skewBoundary_snd,
      skewBoundary_skewChainMap_eq_sub_single g.val p.skewBoundary_snd, hgu]
    abel
  refine ⟨⟨Γ.homologicalCoverLiftIso m v₀ g.val t ht, ⟨g, t, ht, rfl⟩⟩, ?_⟩
  exact HomologicalCoverVert.ext hgu (add_sub_cancel _ _)

/-! ### 3. Projection Homomorphism, Stabilizer Isomorphism, and Neighborhood Equivariance -/

variable {Γ}

/-- On a connected graph, the basepoint projection `homologicalCoverProj` is surjective. -/
theorem homologicalCoverProj_surjective (hconn : Γ.Connected) :
    Function.Surjective (Γ.homologicalCoverProj m v₀) := fun u ↦
  ⟨⟨(u, walkSkewChain (ZMod m) (hconn v₀ u).some), skewBoundary_walkSkewChain (ZMod m) _⟩, rfl⟩

/-- When `Γ` is connected, every `φ ∈ Γ.homologicalCoverLiftSubgroup m v₀ G` projects to a unique
base automorphism `g ∈ G`. -/
theorem existsUnique_base_of_mem_liftSubgroup (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ))
    (φ : Γ.homologicalCoverLiftSubgroup m v₀ G) :
    ∃! g : G, ∀ p : Γ.HomologicalCoverVert m v₀,
      Γ.homologicalCoverProj m v₀ ((φ : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) p) =
        (g : Γ ≃g Γ) (Γ.homologicalCoverProj m v₀ p) := by
  obtain ⟨g₀, t₀, ht₀, hφ⟩ := φ.property
  refine ⟨g₀, fun p ↦ by rw [hφ, homologicalCoverProj_liftIso], fun g hg ↦ ?_⟩
  ext u
  obtain ⟨p, rfl⟩ := homologicalCoverProj_surjective m v₀ hconn u
  have h₁ := hg p
  rw [hφ, homologicalCoverProj_liftIso] at h₁
  exact h₁.symm

/-- Canonical group homomorphism `homologicalCoverLiftSubgroup G →* G` projecting each lifted
automorphism to its unique underlying base automorphism when `Γ` is connected. -/
noncomputable def homologicalCoverProjHom (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ)) :
    Γ.homologicalCoverLiftSubgroup m v₀ G →* G where
  toFun φ := (existsUnique_base_of_mem_liftSubgroup m v₀ hconn G φ).choose
  map_one' :=
    ((existsUnique_base_of_mem_liftSubgroup m v₀ hconn G 1).choose_spec.2 1
      (fun _ ↦ rfl)).symm
  map_mul' φ ψ := by
    have hφ := (existsUnique_base_of_mem_liftSubgroup m v₀ hconn G φ).choose_spec.1
    have hψ := (existsUnique_base_of_mem_liftSubgroup m v₀ hconn G ψ).choose_spec.1
    refine ((existsUnique_base_of_mem_liftSubgroup m v₀ hconn G (φ * ψ)).choose_spec.2
      ((existsUnique_base_of_mem_liftSubgroup m v₀ hconn G φ).choose *
        (existsUnique_base_of_mem_liftSubgroup m v₀ hconn G ψ).choose) fun p ↦ ?_).symm
    change Γ.homologicalCoverProj m v₀ (φ.val (ψ.val p)) = _
    rw [hφ (ψ.val p), hψ p]
    rfl

lemma homologicalCoverProj_liftSubgroup_apply (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ))
    (φ : Γ.homologicalCoverLiftSubgroup m v₀ G) (p : Γ.HomologicalCoverVert m v₀) :
    Γ.homologicalCoverProj m v₀ ((φ : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) p) =
      ((homologicalCoverProjHom m v₀ hconn G φ : G) : Γ ≃g Γ) (Γ.homologicalCoverProj m v₀ p) :=
  (existsUnique_base_of_mem_liftSubgroup m v₀ hconn G φ).choose_spec.1 p

/-- Equivariance of `homologicalCoverProj` with respect to the scalar actions of
`homologicalCoverLiftSubgroup G` and `G`. -/
@[simp, grind =]
theorem homologicalCoverProj_smul (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ))
    (φ : Γ.homologicalCoverLiftSubgroup m v₀ G) (p : Γ.HomologicalCoverVert m v₀) :
    Γ.homologicalCoverProj m v₀ (φ • p) =
      (homologicalCoverProjHom m v₀ hconn G φ) • (Γ.homologicalCoverProj m v₀ p) :=
  homologicalCoverProj_liftSubgroup_apply m v₀ hconn G φ p

@[simp]
lemma homologicalCoverProjHom_liftIso (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ))
    (g : G) (t : SkewChain Γ (ZMod m))
    (ht : skewBoundary Γ (ZMod m) t = Pi.single (g.val v₀) 1 - Pi.single v₀ 1) :
    homologicalCoverProjHom m v₀ hconn G
        ⟨Γ.homologicalCoverLiftIso m v₀ g.val t ht, ⟨g, t, ht, rfl⟩⟩ = g :=
  ((existsUnique_base_of_mem_liftSubgroup m v₀ hconn G
    ⟨Γ.homologicalCoverLiftIso m v₀ g.val t ht, ⟨g, t, ht, rfl⟩⟩).choose_spec.2 g
      fun _ ↦ rfl).symm

@[simp]
lemma homologicalCoverProjHom_deckIso (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ))
    (c : (skewBoundary Γ (ZMod m)).ker) :
    homologicalCoverProjHom m v₀ hconn G
        ⟨Γ.homologicalCoverDeckIso m v₀ c, Γ.homologicalCoverDeckIso_mem_liftSubgroup m v₀ G c⟩ =
      1 :=
  homologicalCoverProjHom_liftIso m v₀ hconn G 1 c.val _

/-- Surjectivity of `homologicalCoverProjHom` when `Γ` is connected. -/
theorem homologicalCoverProjHom_surjective (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ)) :
    Function.Surjective (homologicalCoverProjHom m v₀ hconn G) := fun g ↦ by
  let t := walkSkewChain (ZMod m) (hconn v₀ (g.val v₀)).some
  have ht : skewBoundary Γ (ZMod m) t = Pi.single (g.val v₀) 1 - Pi.single v₀ 1 :=
    skewBoundary_walkSkewChain (ZMod m) _
  exact ⟨⟨Γ.homologicalCoverLiftIso m v₀ g.val t ht, ⟨g, t, ht, rfl⟩⟩,
    homologicalCoverProjHom_liftIso m v₀ hconn G g t ht⟩

/-- An element of `homologicalCoverLiftSubgroup G` lies in the kernel of `homologicalCoverProjHom`
iff it is a deck transformation `homologicalCoverDeckIso c` for some `c ∈ ker skewBoundary`. -/
theorem mem_ker_homologicalCoverProjHom_iff (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ))
    (φ : Γ.homologicalCoverLiftSubgroup m v₀ G) :
    φ ∈ (homologicalCoverProjHom m v₀ hconn G).ker ↔
      ∃ c : (skewBoundary Γ (ZMod m)).ker,
        (φ : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) =
          Γ.homologicalCoverDeckIso m v₀ c := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun hker ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨g, t, ht, hφ⟩ := φ.property
    have hg : g = 1 := by
      have hproj : homologicalCoverProjHom m v₀ hconn G φ = g := by
        have hsub : φ = ⟨Γ.homologicalCoverLiftIso m v₀ g.val t ht, ⟨g, t, ht, rfl⟩⟩ :=
          Subtype.ext hφ
        rw [hsub, homologicalCoverProjHom_liftIso]
      exact hproj.symm.trans hker
    subst hg
    have ht₀ : t ∈ (skewBoundary Γ (ZMod m)).ker := by
      rw [AddMonoidHom.mem_ker, ht]
      simp
    exact ⟨⟨t, ht₀⟩, hφ⟩
  · have hsub : φ =
        ⟨Γ.homologicalCoverDeckIso m v₀ c,
          Γ.homologicalCoverDeckIso_mem_liftSubgroup m v₀ G c⟩ :=
      Subtype.ext hc
    rw [hsub, homologicalCoverProjHom_deckIso]

/-- Group isomorphism between the vertex stabilizer of `p` in `homologicalCoverLiftSubgroup G`
and the vertex stabilizer of `π p` in `G` when `Γ` is connected. -/
noncomputable def homologicalCoverStabilizerMulEquiv (hconn : Γ.Connected)
    (G : Subgroup (Γ ≃g Γ)) (p : Γ.HomologicalCoverVert m v₀) :
    MulAction.stabilizer (Γ.homologicalCoverLiftSubgroup m v₀ G) p ≃*
      MulAction.stabilizer G (Γ.homologicalCoverProj m v₀ p) where
  toFun φ :=
    ⟨homologicalCoverProjHom m v₀ hconn G φ.val, by
      rw [MulAction.mem_stabilizer_iff, ← homologicalCoverProj_smul m v₀ hconn G φ.val p,
        MulAction.mem_stabilizer_iff.mp φ.property]⟩
  invFun g :=
    let hg : g.val.val p.val.1 = p.val.1 := MulAction.mem_stabilizer_iff.mp g.property
    let t : SkewChain Γ (ZMod m) := p.val.2 - skewChainMap g.val.val p.val.2
    have ht : skewBoundary Γ (ZMod m) t = Pi.single (g.val.val v₀) 1 - Pi.single v₀ 1 := by
      rw [map_sub, p.skewBoundary_snd,
        skewBoundary_skewChainMap_eq_sub_single g.val.val p.skewBoundary_snd, hg]
      abel
    ⟨⟨Γ.homologicalCoverLiftIso m v₀ g.val.val t ht, ⟨g.val, t, ht, rfl⟩⟩,
      HomologicalCoverVert.ext hg (add_sub_cancel _ _)⟩
  left_inv φ := by
    obtain ⟨⟨_, ⟨g, t, ht, rfl⟩⟩, hfix⟩ := φ
    have hfix_fst : g.val p.val.1 = p.val.1 := congrArg (fun q ↦ q.val.1) hfix
    have hfix_snd : skewChainMap g.val p.val.2 + t = p.val.2 := congrArg (fun q ↦ q.val.2) hfix
    have ht_eq : t = p.val.2 - skewChainMap g.val p.val.2 := eq_sub_of_add_eq' hfix_snd
    ext q : 3
    simp only [homologicalCoverProjHom_liftIso]
    refine HomologicalCoverVert.ext rfl ?_
    rw [homologicalCoverLiftIso_snd, homologicalCoverLiftIso_snd, ht_eq]
  right_inv g := by
    ext : 1
    exact homologicalCoverProjHom_liftIso m v₀ hconn G g.val _ _
  map_mul' φ ψ := Subtype.ext (map_mul (homologicalCoverProjHom m v₀ hconn G) φ.val ψ.val)

@[simp]
lemma homologicalCoverStabilizerMulEquiv_apply_coe (hconn : Γ.Connected)
    (G : Subgroup (Γ ≃g Γ)) (p : Γ.HomologicalCoverVert m v₀)
    (φ : MulAction.stabilizer (Γ.homologicalCoverLiftSubgroup m v₀ G) p) :
    (homologicalCoverStabilizerMulEquiv m v₀ hconn G p φ : G) =
      homologicalCoverProjHom m v₀ hconn G φ.val := rfl

/-- Any element `φ` stabilizing `p` maps `(Γ.homologicalCover m v₀).neighborSet p` into itself. -/
theorem stabilizer_apply_mem_neighborSet (G : Subgroup (Γ ≃g Γ))
    (p : Γ.HomologicalCoverVert m v₀)
    (φ : MulAction.stabilizer (Γ.homologicalCoverLiftSubgroup m v₀ G) p)
    (w : (Γ.homologicalCover m v₀).neighborSet p) :
    (φ.val : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) w.val ∈
      (Γ.homologicalCover m v₀).neighborSet p := by
  have hfix : (φ.val : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) p = p := φ.property
  have hadj : (Γ.homologicalCover m v₀).Adj
      ((φ.val : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) p)
      ((φ.val : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) w.val) :=
    (φ.val : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀).map_adj_iff.mpr w.property
  rw [hfix] at hadj
  exact hadj

/-- Equivariance of `homologicalCoverNeighborEquiv p` with the stabilizer isomorphism
`homologicalCoverStabilizerMulEquiv`. -/
theorem homologicalCoverNeighborEquiv_stabilizer_apply (hconn : Γ.Connected)
    (G : Subgroup (Γ ≃g Γ)) (p : Γ.HomologicalCoverVert m v₀)
    (φ : MulAction.stabilizer (Γ.homologicalCoverLiftSubgroup m v₀ G) p)
    (w : (Γ.homologicalCover m v₀).neighborSet p) :
    (Γ.homologicalCoverNeighborEquiv m v₀ p
        ⟨(φ.val : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) w.val,
          stabilizer_apply_mem_neighborSet m v₀ G p φ w⟩ : V) =
      ((homologicalCoverStabilizerMulEquiv m v₀ hconn G p φ : G) : Γ ≃g Γ) w.val.val.1 := by
  rw [homologicalCoverNeighborEquiv_apply_coe, homologicalCoverStabilizerMulEquiv_apply_coe]
  exact homologicalCoverProj_liftSubgroup_apply m v₀ hconn G φ.val w.val

/-! ### 4. Involution Lifting for Odd `m` and Subgroup-Generation Lifting -/

/-- When `Γ` is connected and `m` is odd, every element `f ∈ G` satisfying `f * f = 1` lifts to an
element `f̃ ∈ Γ.homologicalCoverLiftSubgroup m v₀ G` projecting to `f` with `f̃ * f̃ = 1`. -/
theorem exists_involution_lift_of_odd (hconn : Γ.Connected) (hm : Odd m) (G : Subgroup (Γ ≃g Γ))
    {f : G} (hf : f * f = 1) :
    ∃ f_lift : Γ.homologicalCoverLiftSubgroup m v₀ G,
      homologicalCoverProjHom m v₀ hconn G f_lift = f ∧ f_lift * f_lift = 1 := by
  obtain ⟨k, rfl⟩ := hm
  let inv2 : ZMod (2 * k + 1) := (k + 1 : ℕ)
  have hinv2 : inv2 + inv2 = 1 := by
    have hnat : (k + 1) + (k + 1) = (2 * k + 1) + 1 := by omega
    calc
      inv2 + inv2 = (((k + 1) + (k + 1) : ℕ) : ZMod (2 * k + 1)) := by
        simp [inv2, Nat.cast_add]
      _ = (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by rw [hnat]
      _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have hf_iso : f.val * f.val = 1 := congrArg Subtype.val hf
  have hf_apply : ∀ u : V, f.val (f.val u) = u := fun u ↦ DFunLike.congr_fun hf_iso u
  let s : SkewChain Γ (ZMod (2 * k + 1)) :=
    walkSkewChain (ZMod (2 * k + 1)) (hconn v₀ (f.val v₀)).some
  have hs : skewBoundary Γ (ZMod (2 * k + 1)) s = Pi.single (f.val v₀) 1 - Pi.single v₀ 1 :=
    skewBoundary_walkSkewChain (ZMod (2 * k + 1)) _
  let t : SkewChain Γ (ZMod (2 * k + 1)) := skewChainScale inv2 (s - skewChainMap f.val s)
  have ht : skewBoundary Γ (ZMod (2 * k + 1)) t = Pi.single (f.val v₀) 1 - Pi.single v₀ 1 := by
    ext x
    rw [skewBoundary_skewChainScale, map_sub,
      skewBoundary_skewChainMap_eq_sub_single f.val hs, hf_apply v₀, hs]
    let a : ZMod (2 * k + 1) := (Pi.single (f.val v₀) 1 : V → ZMod (2 * k + 1)) x
    let b : ZMod (2 * k + 1) := (Pi.single v₀ 1 : V → ZMod (2 * k + 1)) x
    change inv2 * ((a - b) - (b - a)) = a - b
    have hdouble : (a - b) - (b - a) = (1 + 1) * (a - b) := by
      rw [add_mul, one_mul]
      abel
    rw [hdouble, ← mul_assoc, mul_add, mul_one, hinv2, one_mul]
  let f_lift : Γ.homologicalCoverLiftSubgroup (2 * k + 1) v₀ G :=
    ⟨Γ.homologicalCoverLiftIso (2 * k + 1) v₀ f.val t ht, ⟨f, t, ht, rfl⟩⟩
  refine ⟨f_lift, homologicalCoverProjHom_liftIso (2 * k + 1) v₀ hconn G f t ht, ?_⟩
  ext p : 2
  have hmul := Γ.homologicalCoverLiftIso_mul (2 * k + 1) v₀ f.val f.val t t ht ht
  change (Γ.homologicalCoverLiftIso (2 * k + 1) v₀ f.val t ht *
    Γ.homologicalCoverLiftIso (2 * k + 1) v₀ f.val t ht) p = p
  rw [hmul]
  have hanti : skewChainMap f.val t + t = 0 := by
    have hf2 : skewChainMap f.val (skewChainMap f.val s) = s := by
      rw [← skewChainMap_mul, hf_iso, skewChainMap_one]
      rfl
    change skewChainMap f.val (skewChainScale inv2 (s - skewChainMap f.val s)) +
      skewChainScale inv2 (s - skewChainMap f.val s) = 0
    rw [skewChainMap_skewChainScale, map_sub, hf2, ← map_add, sub_add_sub_cancel, sub_self,
      map_zero]
  refine HomologicalCoverVert.ext (hf_apply p.val.1) ?_
  rw [homologicalCoverLiftIso_snd, hf_iso, skewChainMap_one, hanti, add_zero]
  rfl

/-- Pulling back a subgroup `S : Subgroup G` along `homologicalCoverProjHom` recovers precisely
the lifted automorphisms belonging to `homologicalCoverLiftSubgroup (S.map G.subtype)`. -/
theorem mem_comap_homologicalCoverProjHom_iff (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ))
    (S : Subgroup G) (φ : Γ.homologicalCoverLiftSubgroup m v₀ G) :
    φ ∈ S.comap (homologicalCoverProjHom m v₀ hconn G) ↔
      (φ : Γ.homologicalCover m v₀ ≃g Γ.homologicalCover m v₀) ∈
        Γ.homologicalCoverLiftSubgroup m v₀ (S.map G.subtype) := by
  rw [Subgroup.mem_comap]
  refine ⟨fun hS ↦ ?_, fun ⟨⟨_, g, hgS, rfl⟩, t, ht, hφ⟩ ↦ ?_⟩
  · obtain ⟨g, t, ht, hφ⟩ := φ.property
    have hproj : homologicalCoverProjHom m v₀ hconn G φ = g := by
      have hsub : φ = ⟨Γ.homologicalCoverLiftIso m v₀ g.val t ht, ⟨g, t, ht, rfl⟩⟩ :=
        Subtype.ext hφ
      rw [hsub, homologicalCoverProjHom_liftIso]
    rw [hproj] at hS
    exact ⟨⟨g.val, ⟨g, hS, rfl⟩⟩, t, ht, hφ⟩
  · have ht' : skewBoundary Γ (ZMod m) t = Pi.single (g.val v₀) 1 - Pi.single v₀ 1 := ht
    have hproj : homologicalCoverProjHom m v₀ hconn G φ = g := by
      have hsub : φ = ⟨Γ.homologicalCoverLiftIso m v₀ g.val t ht', ⟨g, t, ht', rfl⟩⟩ :=
        Subtype.ext hφ
      rw [hsub, homologicalCoverProjHom_liftIso]
    rwa [hproj]

/-- If `S : Subgroup G` and `f : G` generate `G` (`S ⊔ Subgroup.zpowers f = ⊤`), then for any lift
`f_lift` of `f`, `S.comap (homologicalCoverProjHom ...) ⊔ Subgroup.zpowers f_lift = ⊤`. -/
theorem sup_zpowers_lift_eq_top (hconn : Γ.Connected) (G : Subgroup (Γ ≃g Γ)) (S : Subgroup G)
    {f : G} {f_lift : Γ.homologicalCoverLiftSubgroup m v₀ G}
    (hf_proj : homologicalCoverProjHom m v₀ hconn G f_lift = f)
    (hgen : S ⊔ Subgroup.zpowers f = ⊤) :
    S.comap (homologicalCoverProjHom m v₀ hconn G) ⊔ Subgroup.zpowers f_lift = ⊤ := by
  set Φ := homologicalCoverProjHom m v₀ hconn G
  set H := S.comap Φ ⊔ Subgroup.zpowers f_lift
  have hsurj : Function.Surjective Φ := homologicalCoverProjHom_surjective m v₀ hconn G
  have htop_le : (⊤ : Subgroup G) ≤ H.map Φ := by
    rw [← hgen]
    refine sup_le (fun s hs ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
    · obtain ⟨y, rfl⟩ := hsurj s
      exact Subgroup.mem_map_of_mem Φ (Subgroup.mem_sup_left hs)
    · exact ⟨f_lift, Subgroup.mem_sup_right (Subgroup.mem_zpowers f_lift), hf_proj⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hyH, hyx⟩ := Subgroup.mem_map.mp (htop_le trivial : Φ x ∈ H.map Φ)
  have hker : x * y⁻¹ ∈ S.comap Φ := by
    rw [Subgroup.mem_comap, map_mul, map_inv, hyx, mul_inv_cancel]
    exact S.one_mem
  have hxy : x * y⁻¹ ∈ H := Subgroup.mem_sup_left hker
  simpa [mul_assoc] using H.mul_mem hxy hyH

/-- Coset-cover specialization of `sup_zpowers_lift_eq_top`: if every `g : G` satisfies
`g ∈ S ∨ g * f⁻¹ ∈ S`, then
`S.comap (homologicalCoverProjHom ...) ⊔ Subgroup.zpowers f_lift = ⊤`. -/
theorem sup_zpowers_lift_eq_top_of_mem_or_mul_inv_mem (hconn : Γ.Connected)
    (G : Subgroup (Γ ≃g Γ)) (S : Subgroup G) {f : G}
    {f_lift : Γ.homologicalCoverLiftSubgroup m v₀ G}
    (hf_proj : homologicalCoverProjHom m v₀ hconn G f_lift = f)
    (hcoset : ∀ g : G, g ∈ S ∨ g * f⁻¹ ∈ S) :
    S.comap (homologicalCoverProjHom m v₀ hconn G) ⊔ Subgroup.zpowers f_lift = ⊤ := by
  refine sup_zpowers_lift_eq_top m v₀ hconn G S hf_proj ?_
  rw [eq_top_iff]
  intro g _
  rcases hcoset g with hg | hgf
  · exact Subgroup.mem_sup_left hg
  · have hf_mem : f ∈ S ⊔ Subgroup.zpowers f :=
      Subgroup.mem_sup_right (Subgroup.mem_zpowers f)
    have hgf_mem : g * f⁻¹ ∈ S ⊔ Subgroup.zpowers f := Subgroup.mem_sup_left hgf
    simpa [mul_assoc] using (S ⊔ Subgroup.zpowers f).mul_mem hgf_mem hf_mem

end AutomorphismLifting

/-! ### 5. Concrete Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- On `K_3` (`⊤ : SimpleGraph (Fin 3)`) with odd modulus `m = 3`, the homological cover has
`3 * 3 ^ 1 = 9` vertices. -/
theorem card_homologicalCoverVert_completeGraph_fin_three_three :
    Fintype.card ((⊤ : SimpleGraph (Fin 3)).HomologicalCoverVert 3 0) = 9 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  rw [card_homologicalCoverVert hconn 3 0]
  decide

/-- The homological `ZMod 3`-cover of `K_3` is connected. -/
theorem connected_homologicalCover_completeGraph_fin_three_three :
    ((⊤ : SimpleGraph (Fin 3)).homologicalCover 3 0).Connected :=
  (connected_top : (⊤ : SimpleGraph (Fin 3)).Connected).homologicalCover 3 0

/-- The homological `ZMod 3`-cover of `K_3` is `2`-regular (hence a `9`-cycle). -/
theorem isRegularOfDegree_homologicalCover_completeGraph_fin_three_three :
    ((⊤ : SimpleGraph (Fin 3)).homologicalCover 3 0).IsRegularOfDegree 2 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using (IsRegularOfDegree.top :
      (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree (Fintype.card (Fin 3) - 1))
  exact hreg.homologicalCover

/-- The full lifted automorphism group acts vertex-transitively on the `ZMod 3`-cover of `K_3`. -/
theorem isPretransitive_homologicalCover_completeGraph_fin_three_three :
    MulAction.IsPretransitive
      ((⊤ : SimpleGraph (Fin 3)).homologicalCoverLiftSubgroup 3 0 ⊤)
      ((⊤ : SimpleGraph (Fin 3)).HomologicalCoverVert 3 0) := by
  have : MulAction.IsPretransitive
      (⊤ : Subgroup ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)))) (Fin 3) :=
    ⟨fun u v ↦ ⟨⟨Iso.completeGraph (Equiv.swap u v), trivial⟩, Equiv.swap_apply_left u v⟩⟩
  exact isPretransitive_homologicalCoverLiftSubgroup (⊤ : SimpleGraph (Fin 3)) 3 0 ⊤

/-- On `K_3` at odd modulus `m = 3`, the transposition `swap 0 1` lifts to a nontrivial involution
in `homologicalCoverLiftSubgroup ⊤`. -/
theorem exists_nontrivial_involution_lift_completeGraph_fin_three_three :
    ∃ f_lift : (⊤ : SimpleGraph (Fin 3)).homologicalCoverLiftSubgroup 3 0 ⊤,
      f_lift ≠ 1 ∧ f_lift * f_lift = 1 ∧
        homologicalCoverProjHom 3 0 (connected_top : (⊤ : SimpleGraph (Fin 3)).Connected) ⊤
          f_lift = ⟨Iso.completeGraph (Equiv.swap (0 : Fin 3) 1), trivial⟩ := by
  let τ : (⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)) :=
    Iso.completeGraph (Equiv.swap (0 : Fin 3) 1)
  have hτ_sq : (⟨τ, trivial⟩ :
      (⊤ : Subgroup ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3))))) *
      ⟨τ, trivial⟩ = 1 := by
    refine Subtype.ext (RelIso.ext fun x ↦ ?_)
    exact Equiv.swap_apply_self 0 1 x
  obtain ⟨f_lift, hf_proj, hf_sq⟩ :=
    exists_involution_lift_of_odd 3 0 (connected_top : (⊤ : SimpleGraph (Fin 3)).Connected)
      ⟨1, rfl⟩ ⊤ hτ_sq
  have hne : f_lift ≠ 1 := fun h1 ↦ by
    rw [h1, map_one] at hf_proj
    have h0 := DFunLike.congr_fun (congrArg Subtype.val hf_proj) (0 : Fin 3)
    change (0 : Fin 3) = Equiv.swap (0 : Fin 3) 1 0 at h0
    rw [Equiv.swap_apply_left] at h0
    exact Fin.zero_ne_one h0
  exact ⟨f_lift, hne, hf_sq, hf_proj⟩

/-- **Tree collapse (sharpness of positive cyclomatic number)**: for any finite tree `Γ` and every
`m : ℕ` with `[NeZero m]`, `HomologicalCoverVert` has the same cardinality as `V`. -/
theorem IsTree.card_homologicalCoverVert {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (htree : Γ.IsTree) (m : ℕ) [NeZero m] (v₀ : V) :
    Fintype.card (Γ.HomologicalCoverVert m v₀) = Fintype.card V := by
  rw [SimpleGraph.card_homologicalCoverVert htree.connected m v₀, htree.card_edgeFinset,
    Nat.sub_self, pow_zero, mul_one]

/-- On `pathGraph 3` (`|V| = 3`, `|E| = 2`),
`Fintype.card (HomologicalCoverVert (pathGraph 3) m 0) = 3` for every `m : ℕ` with `[NeZero m]`. -/
theorem card_homologicalCoverVert_pathGraph_three (m : ℕ) [NeZero m] :
    Fintype.card ((pathGraph 3).HomologicalCoverVert m 0) = 3 := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hedge : (pathGraph 3).edgeFinset.card = 2 := by decide
  rw [card_homologicalCoverVert hconn m 0, hedge, Fintype.card_fin]
  simp

/-- The antipodal involution `x ↦ x + 2` on `cycleGraph 4`. -/
def cycleGraphFourAntipode : cycleGraph 4 ≃g cycleGraph 4 where
  toFun x := x + 2
  invFun x := x + 2
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

/-- `cycleGraphFourAntipode` is an involution in `cycleGraph 4 ≃g cycleGraph 4`. -/
theorem cycleGraphFourAntipode_mul_self :
    cycleGraphFourAntipode * cycleGraphFourAntipode = 1 := by
  ext x
  fin_cases x <;> decide

/-- **Sharpness of `Odd m` in `exists_involution_lift_of_odd`**: at even modulus `m = 2`, the
antipodal involution `cycleGraphFourAntipode` on `cycleGraph 4` admits NO involution lift in
`homologicalCoverLiftSubgroup 2 0 ⊤`. -/
theorem not_exists_involution_lift_cycleGraph_four_two
    (hconn : (cycleGraph 4).Connected :=
      Connected.mono pathGraph_le_cycleGraph (connected_pathGraph_add_one 3)) :
    ¬∃ f_lift : (cycleGraph 4).homologicalCoverLiftSubgroup 2 0 ⊤,
      homologicalCoverProjHom 2 0 hconn ⊤ f_lift =
        ⟨cycleGraphFourAntipode, trivial⟩ ∧
      f_lift * f_lift = 1 := by
  rintro ⟨f_lift, hf_proj, hf_sq⟩
  obtain ⟨g, t, ht, hφ⟩ := f_lift.property
  have hg : g = ⟨cycleGraphFourAntipode, trivial⟩ := by
    have hsub : f_lift = ⟨(cycleGraph 4).homologicalCoverLiftIso 2 0 g.val t ht, ⟨g, t, ht, rfl⟩⟩ :=
      Subtype.ext hφ
    rw [hsub, homologicalCoverProjHom_liftIso] at hf_proj
    exact hf_proj
  subst hg
  have hsq_iso : (cycleGraph 4).homologicalCoverLiftIso 2 0 cycleGraphFourAntipode t ht *
      (cycleGraph 4).homologicalCoverLiftIso 2 0 cycleGraphFourAntipode t ht = 1 := by
    have := congrArg Subtype.val hf_sq
    simpa [hφ] using this
  rw [homologicalCoverLiftIso_mul] at hsq_iso
  have hbp := congrArg (fun p ↦ p.val.2)
    (DFunLike.congr_fun hsq_iso ((cycleGraph 4).homologicalCoverBasepoint 2 0))
  simp only [homologicalCoverLiftIso_snd, homologicalCoverBasepoint_snd, map_zero, zero_add,
    RelIso.coe_one, id_eq] at hbp
  let d₀₁ : (cycleGraph 4).Dart := ⟨(0, 1), by decide⟩
  let d₁₂ : (cycleGraph 4).Dart := ⟨(1, 2), by decide⟩
  let d₂₃ : (cycleGraph 4).Dart := ⟨(2, 3), by decide⟩
  have hmap₀₁ : cycleGraphFourAntipode.symm.mapDart d₀₁ = d₂₃ := by decide
  have ht_sum : (t : (cycleGraph 4).Dart → ZMod 2) d₂₃ +
      (t : (cycleGraph 4).Dart → ZMod 2) d₀₁ = 0 := by
    have hd := congrArg (fun c : SkewChain (cycleGraph 4) (ZMod 2) ↦ (c : _ → ZMod 2) d₀₁) hbp
    simpa [hmap₀₁] using hd
  have hbd₁ : skewBoundary (cycleGraph 4) (ZMod 2) t 1 = 0 := by
    rw [ht]; decide
  have hbd₂ : skewBoundary (cycleGraph 4) (ZMod 2) t 2 = 1 := by
    rw [ht]; decide
  have hfilt₁ : Finset.univ.filter (fun d : (cycleGraph 4).Dart ↦ d.snd = 1) =
      {d₀₁, d₁₂.symm} := by decide
  have hfilt₂ : Finset.univ.filter (fun d : (cycleGraph 4).Dart ↦ d.snd = 2) =
      {d₁₂, d₂₃.symm} := by decide
  rw [skewBoundary_apply, hfilt₁, Finset.sum_pair (by decide), skewChain_apply_symm] at hbd₁
  rw [skewBoundary_apply, hfilt₂, Finset.sum_pair (by decide), skewChain_apply_symm] at hbd₂
  have hchar : ∀ x : ZMod 2, -x = x := by decide
  rw [hchar] at hbd₁ hbd₂
  have h10 : (1 : ZMod 2) = 0 := by
    have a01 : (t : (cycleGraph 4).Dart → ZMod 2) d₀₁ =
        (t : (cycleGraph 4).Dart → ZMod 2) d₁₂ := by
      have := congrArg (· + (t : (cycleGraph 4).Dart → ZMod 2) d₁₂) hbd₁
      have hself : ∀ x : ZMod 2, x + x = 0 := by decide
      simpa [add_assoc, hself] using this
    have a23 : (t : (cycleGraph 4).Dart → ZMod 2) d₂₃ =
        (t : (cycleGraph 4).Dart → ZMod 2) d₀₁ := by
      have := congrArg (· + (t : (cycleGraph 4).Dart → ZMod 2) d₀₁) ht_sum
      have hself : ∀ x : ZMod 2, x + x = 0 := by decide
      simpa [add_assoc, hself] using this
    rw [← a01, a23] at hbd₂
    have hself : ∀ x : ZMod 2, x + x = 0 := by decide
    exact hbd₂.symm.trans (hself _)
  exact one_ne_zero h10

end Witnesses

end SimpleGraph
