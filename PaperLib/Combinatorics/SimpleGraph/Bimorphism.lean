/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics

import Mathlib.Data.FunLike.Fintype
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Bijective Graph Homomorphisms, Bimorphism Monoids, and Tree Rigidity

This module develops the theory of bijective graph homomorphisms (`SimpleGraph.BiHom`), the
cancellative bimorphism monoid (`SimpleGraph.Bimorphism`), injective and surjective endomorphism
monoids (`SimpleGraph.MonoEnd`, `SimpleGraph.EpiEnd`), bimorphism equivalence
(`SimpleGraph.BimorphismEquiv`), bimorphism-rigidity (`SimpleGraph.IsBimorphismRigid`, building on
`SimpleGraph.IsRigid` from `PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics`), finite
coincidence with graph automorphisms, the connected-to-acyclic isomorphism theorem, tree bimorphism
rigidity, and sharp infinite counterexamples.

## Main declarations

- Bijective homomorphisms and bimorphism monoids: `SimpleGraph.BiHom`, `SimpleGraph.BiHom.toHom`,
  `SimpleGraph.BiHom.refl`, `SimpleGraph.BiHom.comp`, `SimpleGraph.Iso.toBiHom`,
  `SimpleGraph.BiHom.toIso`, `SimpleGraph.Bimorphism`, `SimpleGraph.Bimorphism.toPerm`,
  `SimpleGraph.Bimorphism.toPerm_injective`, `SimpleGraph.Iso.toBimorphismHom`,
  `SimpleGraph.Iso.toBimorphismHom_injective`, `SimpleGraph.Iso.bimorphismMulEquiv`,
  `SimpleGraph.Bimorphism.unitsMulEquivAut`.
- Neighborhood bounds, Cantor–Schröder–Bernstein, and one-sided endomorphism monoids:
  `SimpleGraph.Hom.mapNeighborSet_injective`,
  `SimpleGraph.Hom.lift_card_neighborSet_le_of_injective`,
  `SimpleGraph.Hom.card_neighborSet_le_of_injective`, `SimpleGraph.BiHom.card_neighborSet_le`,
  `SimpleGraph.Bimorphism.card_neighborSet_le`, `SimpleGraph.Hom.degree_le_of_injective`,
  `SimpleGraph.BiHom.degree_le`, `SimpleGraph.Bimorphism.degree_le`,
  `SimpleGraph.nonempty_equiv_of_injective_hom`, `SimpleGraph.lift_card_eq_of_injective_hom`,
  `SimpleGraph.card_eq_of_injective_hom`, `SimpleGraph.not_exists_injective_hom_of_card_ne`,
  `SimpleGraph.MonoEnd`, `SimpleGraph.EpiEnd`, `SimpleGraph.Bimorphism.toMonoEnd`,
  `SimpleGraph.Bimorphism.toEpiEnd`, `SimpleGraph.not_isRightCancelMul_monoEnd_bot_nat`,
  `SimpleGraph.not_isLeftCancelMul_epiEnd_bot_nat`.
- Bimorphism equivalence, rigidity, finite coincidence, and tree rigidity:
  `SimpleGraph.BimorphismEquiv`, `SimpleGraph.isRigid_iff_forall_eq_one`,
  `SimpleGraph.isRigid_iff_subsingleton`, `SimpleGraph.IsBimorphismRigid`,
  `SimpleGraph.IsBimorphismRigid.isRigid`, `SimpleGraph.Iso.isBimorphismRigid_iff`,
  `SimpleGraph.Bimorphism.toIsoOfFinite`, `SimpleGraph.bimorphismMulEquivAutOfFinite`,
  `SimpleGraph.isBimorphismRigid_iff_isRigid_of_finite`,
  `SimpleGraph.bimorphismEquiv_iff_nonempty_iso_of_finite`,
  `SimpleGraph.Hom.toEmbeddingOfPreconnectedOfIsAcyclic`,
  `SimpleGraph.BiHom.toIsoOfPreconnectedOfIsAcyclic`, `SimpleGraph.IsTree.biHomEquivIso`,
  `SimpleGraph.IsTree.bimorphismEquiv_iff_nonempty_iso`,
  `SimpleGraph.IsTree.bimorphismMulEquivAut`, `SimpleGraph.IsTree.isBimorphismRigid_iff_isRigid`.
- Infinite witnesses and hypothesis-sharpness counterexamples:
  `SimpleGraph.isRigid_natRayGraph`, `SimpleGraph.isBimorphismRigid_natRayGraph`,
  `SimpleGraph.natRayShiftMonoEnd`, `SimpleGraph.nontrivial_monoEnd_natRayGraph`,
  `SimpleGraph.negPairGraph`, `SimpleGraph.isAcyclic_negPairGraph`,
  `SimpleGraph.not_preconnected_negPairGraph`, `SimpleGraph.negPairShiftBimorphism`,
  `SimpleGraph.not_isUnit_negPairShiftBimorphism`, `SimpleGraph.halfChordLineGraph`,
  `SimpleGraph.connected_halfChordLineGraph`, `SimpleGraph.not_isAcyclic_halfChordLineGraph`,
  `SimpleGraph.halfChordShiftBimorphism`, `SimpleGraph.not_isBimorphismRigid_halfChordLineGraph`,
  `SimpleGraph.isRigid_halfChordLineGraph`.

## References

* Thomas D. H. Coleman, Isaac K. Dilley, *Every group-embeddable monoid arises as the bimorphism
  monoid of some graph*, arXiv:2401.02775 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace SimpleGraph

/-! ### 1. Bijective Graph Homomorphisms and the Bimorphism Monoid -/

section BiHomAndBimorphism

variable {V W X Y : Type*}

/-- A *bijective graph homomorphism* from `G` to `H` is a vertex equivalence `V ≃ W` that
preserves adjacency in the forward direction (`G.Adj u v → H.Adj (α u) (α v)`). -/
structure BiHom (G : SimpleGraph V) (H : SimpleGraph W) extends V ≃ W where
  /-- Forward adjacency preservation under `toEquiv`. -/
  map_adj' : ∀ {u v : V}, G.Adj u v → H.Adj (toEquiv u) (toEquiv v)

namespace BiHom

variable {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X} {L : SimpleGraph Y}

/-- `EquivLike` instance on `G.BiHom H` viewing bijective graph homomorphisms as vertex
equivalences `V ≃ W`. -/
instance instEquivLike : EquivLike (G.BiHom H) V W where
  coe α := α.toEquiv
  inv α := α.toEquiv.symm
  left_inv α := α.left_inv
  right_inv α := α.right_inv
  coe_injective' α β h₁ _ := by cases α; cases β; congr; exact DFunLike.coe_injective h₁

/-- `HomClass` instance on `G.BiHom H`. -/
instance instHomClass : HomClass (G.BiHom H) G H where
  map_rel α _ _ h := α.map_adj' h

/-- Every bijective graph homomorphism preserves adjacency. -/
theorem map_adj (α : G.BiHom H) {u v : V} (h : G.Adj u v) : H.Adj (α u) (α v) := α.map_adj' h

/-- Two bijective graph homomorphisms are equal iff they agree on every vertex. -/
@[ext] theorem ext {α β : G.BiHom H} (h : ∀ v, α v = β v) : α = β := DFunLike.ext α β h

@[simp, grind =] lemma coe_toEquiv (α : G.BiHom H) : ⇑α.toEquiv = α := rfl

@[simp, grind =] lemma coe_mk (e : V ≃ W) (h : ∀ {u v : V}, G.Adj u v → H.Adj (e u) (e v)) :
    ⇑(BiHom.mk e @h) = e := rfl

@[simp, grind =] lemma symm_apply_apply (α : G.BiHom H) (v : V) : α.toEquiv.symm (α v) = v :=
  α.toEquiv.symm_apply_apply v

@[simp, grind =] lemma apply_symm_apply (α : G.BiHom H) (w : W) : α (α.toEquiv.symm w) = w :=
  α.toEquiv.apply_symm_apply w

/-- Forget bijectivity and view `α : G.BiHom H` as a graph homomorphism `G →g H`. -/
def toHom (α : G.BiHom H) : G →g H := ⟨α, α.map_adj⟩

lemma toHom_def (α : G.BiHom H) : α.toHom = ⟨α, α.map_adj⟩ := rfl

@[simp, grind =] lemma coe_toHom (α : G.BiHom H) : ⇑α.toHom = α := rfl

@[grind =] lemma toHom_apply (α : G.BiHom H) (v : V) : α.toHom v = α v := rfl

/-- The identity bijective graph homomorphism on `G`. -/
protected def refl (G : SimpleGraph V) : G.BiHom G := ⟨Equiv.refl V, fun h ↦ h⟩

lemma refl_def (G : SimpleGraph V) : BiHom.refl G = ⟨Equiv.refl V, fun h ↦ h⟩ := rfl

@[simp] lemma refl_apply (v : V) : BiHom.refl G v = v := rfl

@[simp] lemma refl_toEquiv : (BiHom.refl G).toEquiv = Equiv.refl V := rfl

/-- Composition of bijective graph homomorphisms (`(β.comp α) v = β (α v)`). -/
def comp (β : H.BiHom K) (α : G.BiHom H) : G.BiHom K :=
  ⟨α.toEquiv.trans β.toEquiv, fun h ↦ β.map_adj (α.map_adj h)⟩

lemma comp_def (β : H.BiHom K) (α : G.BiHom H) :
    β.comp α = ⟨α.toEquiv.trans β.toEquiv, fun h ↦ β.map_adj (α.map_adj h)⟩ := rfl

@[simp, grind =] lemma comp_apply (β : H.BiHom K) (α : G.BiHom H) (v : V) :
    (β.comp α) v = β (α v) := rfl

@[simp, grind =] lemma comp_toEquiv (β : H.BiHom K) (α : G.BiHom H) :
    (β.comp α).toEquiv = α.toEquiv.trans β.toEquiv := rfl

/-- Associativity of `BiHom.comp`. -/
theorem comp_assoc (γ : K.BiHom L) (β : H.BiHom K) (α : G.BiHom H) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl

@[simp, grind =] lemma comp_refl (α : G.BiHom H) : α.comp (BiHom.refl G) = α := by ext; rfl

@[simp, grind =] lemma refl_comp (α : G.BiHom H) : (BiHom.refl H).comp α = α := by ext; rfl

/-- Promote `α : G.BiHom H` to a graph isomorphism `G ≃g H` when `α` reflects adjacency. -/
def toIso (α : G.BiHom H) (h : ∀ {u v : V}, H.Adj (α u) (α v) → G.Adj u v) : G ≃g H where
  toEquiv := α.toEquiv
  map_rel_iff' := ⟨h, α.map_adj⟩

lemma toIso_def (α : G.BiHom H) (h : ∀ {u v : V}, H.Adj (α u) (α v) → G.Adj u v) :
    α.toIso h = ⟨α.toEquiv, ⟨h, α.map_adj⟩⟩ := rfl

@[simp, grind =] lemma toIso_apply (α : G.BiHom H)
    (h : ∀ {u v : V}, H.Adj (α u) (α v) → G.Adj u v) (v : V) : α.toIso h v = α v := rfl

@[simp, grind =] lemma toIso_symm_apply (α : G.BiHom H)
    (h : ∀ {u v : V}, H.Adj (α u) (α v) → G.Adj u v) (w : W) :
    (α.toIso h).symm w = α.toEquiv.symm w := rfl

/-- Finiteness of `G.BiHom H` when `V` and `W` are finite. -/
instance instFinite [Finite V] [Finite W] : Finite (G.BiHom H) := DFunLike.finite _

end BiHom

/-- View a graph isomorphism `φ : G ≃g H` as a bijective graph homomorphism `G.BiHom H`. -/
def Iso.toBiHom {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) : G.BiHom H where
  toEquiv := φ.toEquiv
  map_adj' h := φ.map_adj_iff.mpr h

lemma Iso.toBiHom_def {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    φ.toBiHom = ⟨φ.toEquiv, fun h ↦ φ.map_adj_iff.mpr h⟩ := rfl

@[simp, grind =] lemma Iso.toBiHom_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (v : V) : φ.toBiHom v = φ v := rfl

@[simp, grind =] lemma Iso.toBiHom_toEquiv {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    φ.toBiHom.toEquiv = φ.toEquiv := rfl

@[simp] lemma Iso.toBiHom_refl (G : SimpleGraph V) :
    (Iso.refl : G ≃g G).toBiHom = BiHom.refl G := rfl

@[simp, grind =] lemma Iso.toBiHom_comp {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph X} (ψ : H ≃g K) (φ : G ≃g H) :
    (ψ.comp φ).toBiHom = ψ.toBiHom.comp φ.toBiHom := rfl

@[simp, grind =] lemma BiHom.toIso_toBiHom {G : SimpleGraph V} {H : SimpleGraph W}
    (α : G.BiHom H) (h : ∀ {u v : V}, H.Adj (α u) (α v) → G.Adj u v) :
    (α.toIso h).toBiHom = α := rfl

/-- A bijective graph homomorphism extends to a graph isomorphism with the same underlying map if
and only if it reflects adjacency (`prop:sg_bihom_iso_crit`). -/
theorem BiHom.exists_iso_iff_adj_imp {G : SimpleGraph V} {H : SimpleGraph W} (α : G.BiHom H) :
    (∃ φ : G ≃g H, φ.toBiHom = α) ↔ ∀ ⦃u v : V⦄, H.Adj (α u) (α v) → G.Adj u v :=
  ⟨fun ⟨φ, hφ⟩ _ _ hadj ↦ φ.map_adj_iff.mp (by simpa [← hφ] using hadj),
    fun h ↦ ⟨α.toIso fun hadj ↦ h hadj, rfl⟩⟩

/-- The *bimorphism monoid* of a simple graph `G`, consisting of all bijective graph homomorphisms
from `G` to itself under function composition `(α * β) v = α (β v)` (`def:sg_bihom`). -/
structure Bimorphism (G : SimpleGraph V) extends G.BiHom G

namespace Bimorphism

variable {G : SimpleGraph V}

/-- `EquivLike` instance on `G.Bimorphism`. -/
instance instEquivLike : EquivLike G.Bimorphism V V where
  coe α := α.toBiHom
  inv α := α.toBiHom.toEquiv.symm
  left_inv α := α.toBiHom.left_inv
  right_inv α := α.toBiHom.right_inv
  coe_injective' α β h₁ _ := by cases α; cases β; congr; exact DFunLike.coe_injective h₁

/-- `HomClass` instance on `G.Bimorphism`. -/
instance instHomClass : HomClass G.Bimorphism G G where
  map_rel α _ _ h := α.toBiHom.map_adj h

/-- Two bimorphisms are equal iff they agree on every vertex. -/
@[ext] theorem ext {α β : G.Bimorphism} (h : ∀ v, α v = β v) : α = β := DFunLike.ext α β h

@[simp, grind =] lemma coe_toBiHom (α : G.Bimorphism) : ⇑α.toBiHom = α := rfl

@[simp, grind =] lemma coe_mk (α : G.BiHom G) : ⇑(Bimorphism.mk α) = α := rfl

/-- Underlying graph endomorphism `G →g G` associated to a bimorphism `α : G.Bimorphism`. -/
def toHom (α : G.Bimorphism) : G →g G := α.toBiHom.toHom

/-- Every bimorphism of `G` preserves adjacency. -/
theorem map_adj (α : G.Bimorphism) {u v : V} (h : G.Adj u v) : G.Adj (α u) (α v) :=
  α.toBiHom.map_adj h

@[simp, grind =] lemma coe_toEquiv (α : G.Bimorphism) : ⇑α.toEquiv = α := rfl

@[simp, grind =] lemma coe_toHom (α : G.Bimorphism) : ⇑α.toHom = α := rfl

@[simp, grind =] lemma symm_apply_apply (α : G.Bimorphism) (v : V) :
    α.toEquiv.symm (α v) = v := α.toBiHom.symm_apply_apply v

@[simp, grind =] lemma apply_symm_apply (α : G.Bimorphism) (v : V) :
    α (α.toEquiv.symm v) = v := α.toBiHom.apply_symm_apply v

/-- Promote `α : G.Bimorphism` to an automorphism `G ≃g G` when `α` reflects adjacency. -/
def toIso (α : G.Bimorphism) (h : ∀ {u v : V}, G.Adj (α u) (α v) → G.Adj u v) : G ≃g G :=
  α.toBiHom.toIso h

@[simp, grind =] lemma toIso_apply (α : G.Bimorphism)
    (h : ∀ {u v : V}, G.Adj (α u) (α v) → G.Adj u v) (v : V) : α.toIso h v = α v := rfl

@[simp, grind =] lemma toIso_symm_apply (α : G.Bimorphism)
    (h : ∀ {u v : V}, G.Adj (α u) (α v) → G.Adj u v) (v : V) :
    (α.toIso h).symm v = α.toEquiv.symm v := rfl

/-- Composition monoid instance on `G.Bimorphism` with `1 = ⟨BiHom.refl G⟩` and
`(α * β) v = α (β v)`. -/
instance instMonoid : Monoid G.Bimorphism where
  one := ⟨BiHom.refl G⟩
  mul α β := ⟨α.toBiHom.comp β.toBiHom⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl

/-- `G.Bimorphism` is inhabited by `1`. -/
instance instInhabited : Inhabited G.Bimorphism := ⟨1⟩

/-- Finiteness of `G.Bimorphism` when `V` is finite. -/
instance instFinite [Finite V] : Finite G.Bimorphism := DFunLike.finite _

lemma one_def : (1 : G.Bimorphism) = ⟨BiHom.refl G⟩ := rfl

lemma mul_def (α β : G.Bimorphism) : α * β = ⟨α.toBiHom.comp β.toBiHom⟩ := rfl

@[simp] lemma one_apply (v : V) : (1 : G.Bimorphism) v = v := rfl

@[simp, grind =] lemma mul_apply (α β : G.Bimorphism) (v : V) : (α * β) v = α (β v) := rfl

@[simp, grind =]
lemma pow_apply (α : G.Bimorphism) (n : ℕ) (v : V) : (α ^ n) v = (α : V → V)^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply, ih, Function.iterate_succ_apply]

/-- Canonical monoid homomorphism from `G.Bimorphism` to `Equiv.Perm V`. -/
def toPerm (G : SimpleGraph V) : G.Bimorphism →* Equiv.Perm V where
  toFun α := α.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

lemma toPerm_def (G : SimpleGraph V) (α : G.Bimorphism) : toPerm G α = α.toEquiv := rfl

@[simp, grind =] lemma toPerm_apply (α : G.Bimorphism) (v : V) : toPerm G α v = α v := rfl

@[simp, grind =] lemma toPerm_symm_apply (α : G.Bimorphism) (v : V) :
    (toPerm G α).symm v = α.toEquiv.symm v := rfl

/-- The forgetful monoid homomorphism `Bimorphism.toPerm G` is injective. -/
theorem toPerm_injective (G : SimpleGraph V) : Function.Injective (toPerm G) :=
  fun _ _ h ↦ ext fun v ↦ Equiv.congr_fun h v

/-- `G.Bimorphism` is a two-sided cancellative monoid (`prop:sg_bimorphism_units`). -/
instance instIsCancelMul : IsCancelMul G.Bimorphism where
  mul_left_cancel α β γ h := by
    change α * β = α * γ at h
    exact toPerm_injective G <| mul_left_cancel (a := toPerm G α) (by rw [← map_mul, ← map_mul, h])
  mul_right_cancel β α γ h := by
    change α * β = γ * β at h
    exact toPerm_injective G <| mul_right_cancel (b := toPerm G β) (by rw [← map_mul, ← map_mul, h])

end Bimorphism

/-- Canonical monoid homomorphism embedding the automorphism group `G ≃g G` into `G.Bimorphism`. -/
def Iso.toBimorphismHom (G : SimpleGraph V) : (G ≃g G) →* G.Bimorphism where
  toFun φ := ⟨φ.toBiHom⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma Iso.toBimorphismHom_def (G : SimpleGraph V) (φ : G ≃g G) :
    Iso.toBimorphismHom G φ = ⟨φ.toBiHom⟩ := rfl

@[simp, grind =] lemma Iso.toBimorphismHom_apply (G : SimpleGraph V) (φ : G ≃g G) (v : V) :
    Iso.toBimorphismHom G φ v = φ v := rfl

/-- Inclusion `Iso.toBimorphismHom G : (G ≃g G) →* G.Bimorphism` is injective. -/
theorem Iso.toBimorphismHom_injective (G : SimpleGraph V) :
    Function.Injective (Iso.toBimorphismHom G) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ DFunLike.congr_fun h v

/-- Conjugation by a graph isomorphism `e : G ≃g H` induces a monoid isomorphism
`G.Bimorphism ≃* H.Bimorphism` (`prop:sg_bimorphism_units`). -/
def Iso.bimorphismMulEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.Bimorphism ≃* H.Bimorphism where
  toFun α := ⟨(e.toBiHom.comp α.toBiHom).comp e.symm.toBiHom⟩
  invFun β := ⟨(e.symm.toBiHom.comp β.toBiHom).comp e.toBiHom⟩
  left_inv α := by ext v; simp
  right_inv β := by ext w; simp
  map_mul' α₁ α₂ := by ext w; simp

lemma Iso.bimorphismMulEquiv_def {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (α : G.Bimorphism) :
    e.bimorphismMulEquiv α = ⟨(e.toBiHom.comp α.toBiHom).comp e.symm.toBiHom⟩ := rfl

@[simp, grind =] lemma Iso.bimorphismMulEquiv_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (α : G.Bimorphism) (w : W) : e.bimorphismMulEquiv α w = e (α (e.symm w)) := rfl

@[simp, grind =] lemma Iso.bimorphismMulEquiv_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (β : H.Bimorphism) (v : V) :
    e.bimorphismMulEquiv.symm β v = e.symm (β (e v)) := rfl

/-- The group of units `(G.Bimorphism)ˣ` is canonically isomorphic to the graph automorphism group
`G ≃g G` (`prop:sg_bimorphism_units`). -/
def Bimorphism.unitsMulEquivAut (G : SimpleGraph V) : (G.Bimorphism)ˣ ≃* (G ≃g G) where
  toFun u := (u : G.Bimorphism).toIso fun {x y} hadj ↦ by
    have hx : (↑u⁻¹ : G.Bimorphism) ((u : G.Bimorphism) x) = x := DFunLike.congr_fun u.inv_mul x
    have hy : (↑u⁻¹ : G.Bimorphism) ((u : G.Bimorphism) y) = y := DFunLike.congr_fun u.inv_mul y
    have h := (↑u⁻¹ : G.Bimorphism).map_adj hadj
    rwa [hx, hy] at h
  invFun φ := (Iso.toBimorphismHom G).toHomUnits φ
  left_inv u := Units.ext (by ext v; rfl)
  right_inv φ := RelIso.ext fun _ ↦ rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ rfl

lemma Bimorphism.unitsMulEquivAut_def (G : SimpleGraph V) (u : (G.Bimorphism)ˣ) (v : V) :
    Bimorphism.unitsMulEquivAut G u v = (u : G.Bimorphism) v := rfl

@[simp, grind =] lemma Bimorphism.unitsMulEquivAut_apply {G : SimpleGraph V}
    (u : (G.Bimorphism)ˣ) (v : V) : Bimorphism.unitsMulEquivAut G u v = (u : G.Bimorphism) v := rfl

@[simp, grind =] lemma Bimorphism.unitsMulEquivAut_apply_symm_apply {G : SimpleGraph V}
    (u : (G.Bimorphism)ˣ) (v : V) :
    (Bimorphism.unitsMulEquivAut G u).symm v = (↑u⁻¹ : G.Bimorphism) v := by
  change (u : G.Bimorphism).toEquiv.symm v = (↑u⁻¹ : G.Bimorphism) v
  rw [Equiv.symm_apply_eq]
  exact (DFunLike.congr_fun u.mul_inv v).symm

@[simp, grind =] lemma Bimorphism.unitsMulEquivAut_symm_val_apply {G : SimpleGraph V}
    (φ : G ≃g G) (v : V) : ((Bimorphism.unitsMulEquivAut G).symm φ : G.Bimorphism) v = φ v := rfl

@[simp, grind =] lemma Bimorphism.unitsMulEquivAut_symm_inv_apply {G : SimpleGraph V}
    (φ : G ≃g G) (v : V) :
    ((↑((Bimorphism.unitsMulEquivAut G).symm φ)⁻¹) : G.Bimorphism) v = φ.symm v := rfl

/-- A bimorphism `α : G.Bimorphism` is a unit iff it arises from an automorphism of `G`. -/
theorem Bimorphism.isUnit_iff_exists_aut {G : SimpleGraph V} (α : G.Bimorphism) :
    IsUnit α ↔ ∃ φ : G ≃g G, Iso.toBimorphismHom G φ = α :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨Bimorphism.unitsMulEquivAut G u, by ext v; exact DFunLike.congr_fun hu v⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨(Bimorphism.unitsMulEquivAut G).symm φ, hφ⟩⟩

end BiHomAndBimorphism

/-! ### 2. Neighborhood Bounds, Cantor–Schröder–Bernstein, and One-Sided Endomorphism Monoids -/

section NeighborhoodAndCSB

open Cardinal

/-- An injective graph homomorphism restricts to an injection on every vertex neighborhood. -/
theorem Hom.mapNeighborSet_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (v : V) :
    Function.Injective (f.mapNeighborSet v) := by
  rintro ⟨w₁, _⟩ ⟨w₂, _⟩ h
  exact Subtype.ext (hf (congrArg Subtype.val h))

/-- Universe-polymorphic neighborhood cardinality monotonicity under an injective graph
homomorphism (`prop:sg_injective_hom_degree`). -/
theorem Hom.lift_card_neighborSet_le_of_injective {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) (v : V) :
    Cardinal.lift.{v} #(G.neighborSet v) ≤ Cardinal.lift.{u} #(H.neighborSet (f v)) :=
  Cardinal.lift_mk_le'.mpr ⟨⟨f.mapNeighborSet v, f.mapNeighborSet_injective hf v⟩⟩

/-- Same-universe neighborhood cardinality monotonicity under an injective graph homomorphism
(`prop:sg_injective_hom_degree`). -/
theorem Hom.card_neighborSet_le_of_injective {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (v : V) :
    #(G.neighborSet v) ≤ #(H.neighborSet (f v)) :=
  Cardinal.mk_le_of_injective (f.mapNeighborSet_injective hf v)

/-- Universe-polymorphic neighborhood cardinality monotonicity for a bijective graph homomorphism
(`prop:sg_injective_hom_degree`). -/
theorem BiHom.lift_card_neighborSet_le {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (α : G.BiHom H) (v : V) :
    Cardinal.lift.{v} #(G.neighborSet v) ≤ Cardinal.lift.{u} #(H.neighborSet (α v)) :=
  α.toHom.lift_card_neighborSet_le_of_injective α.injective v

/-- Same-universe neighborhood cardinality monotonicity for a bijective graph homomorphism
(`prop:sg_injective_hom_degree`). -/
theorem BiHom.card_neighborSet_le {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (α : G.BiHom H) (v : V) : #(G.neighborSet v) ≤ #(H.neighborSet (α v)) :=
  α.toHom.card_neighborSet_le_of_injective α.injective v

/-- Neighborhood cardinality monotonicity for a bimorphism (`prop:sg_injective_hom_degree`). -/
theorem Bimorphism.card_neighborSet_le {V : Type u} {G : SimpleGraph V} (β : G.Bimorphism)
    (v : V) : #(G.neighborSet v) ≤ #(G.neighborSet (β v)) :=
  β.toBiHom.card_neighborSet_le v

/-- Finite vertex degree monotonicity under an injective graph homomorphism when both neighborhoods
are finite (`prop:sg_injective_hom_degree`). -/
theorem Hom.degree_le_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (v : V)
    [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (f v))] :
    G.degree v ≤ H.degree (f v) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective (f.mapNeighborSet v) (f.mapNeighborSet_injective hf v)

/-- Finite vertex degree monotonicity for a bijective graph homomorphism
(`prop:sg_injective_hom_degree`). -/
theorem BiHom.degree_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (α : G.BiHom H) (v : V) [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (α v))] :
    G.degree v ≤ H.degree (α v) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective (α.toHom.mapNeighborSet v)
    (α.toHom.mapNeighborSet_injective α.injective v)

/-- Finite vertex degree monotonicity for a bimorphism (`prop:sg_injective_hom_degree`). -/
theorem Bimorphism.degree_le {V : Type*} {G : SimpleGraph V} (β : G.Bimorphism) (v : V)
    [Fintype (G.neighborSet v)] [Fintype (G.neighborSet (β v))] :
    G.degree v ≤ G.degree (β v) :=
  β.toBiHom.degree_le v

/-- **Cantor–Schröder–Bernstein for mutual graph monomorphisms** (`prop:sg_csb_injective_hom`):
mutual injective graph homomorphisms `G →g H` and `H →g G` induce a bijection `V ≃ W`. -/
theorem nonempty_equiv_of_injective_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (g : H →g G) (hg : Function.Injective g) :
    Nonempty (V ≃ W) :=
  Function.Embedding.antisymm ⟨f, hf⟩ ⟨g, hg⟩

/-- Universe-polymorphic cardinal equality of vertex types from mutual injective graph
homomorphisms (`prop:sg_csb_injective_hom`). -/
theorem lift_card_eq_of_injective_hom {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) (g : H →g G)
    (hg : Function.Injective g) : Cardinal.lift.{v} #V = Cardinal.lift.{u} #W :=
  Cardinal.lift_mk_eq'.mpr (nonempty_equiv_of_injective_hom f hf g hg)

/-- Same-universe cardinal equality `#V = #W` from mutual injective graph homomorphisms
(`prop:sg_csb_injective_hom`). -/
theorem card_eq_of_injective_hom {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (g : H →g G) (hg : Function.Injective g) :
    #V = #W :=
  le_antisymm (Cardinal.mk_le_of_injective hf) (Cardinal.mk_le_of_injective hg)

/-- Distinct vertex cardinalities `#V ≠ #W` obstruct mutual injective graph homomorphisms
(`prop:sg_csb_injective_hom`). -/
theorem not_exists_injective_hom_of_card_ne {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hne : #V ≠ #W) : ¬ ∃ (f : G →g H) (g : H →g G), Function.Injective f ∧ Function.Injective g :=
  fun ⟨f, g, hf, hg⟩ ↦ hne (card_eq_of_injective_hom f hf g hg)

end NeighborhoodAndCSB

section MonoAndEpiEnd

variable {V : Type*}

/-- The monoid of *monomorphic (injective) endomorphisms* of a simple graph `G`
(`def:sg_mono_epi_end`). -/
structure MonoEnd (G : SimpleGraph V) extends G →g G where
  /-- Injectivity of the underlying vertex map. -/
  injective' : Function.Injective toFun

namespace MonoEnd

variable {G : SimpleGraph V}

/-- `FunLike` instance on `G.MonoEnd`. -/
instance instFunLike : FunLike G.MonoEnd V V where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact RelHom.coe_fn_injective h

/-- `EmbeddingLike` instance on `G.MonoEnd`. -/
instance instEmbeddingLike : EmbeddingLike G.MonoEnd V V where
  injective' f := f.injective'

/-- `HomClass` instance on `G.MonoEnd`. -/
instance instHomClass : HomClass G.MonoEnd G G where
  map_rel f _ _ h := f.map_rel' h

/-- Underlying graph endomorphism `G →g G` of `f : G.MonoEnd`. -/
def toHom (f : G.MonoEnd) : G →g G := f.toRelHom

/-- Every `f : G.MonoEnd` is injective on vertices. -/
theorem injective (f : G.MonoEnd) : Function.Injective f := f.injective'

/-- Every `f : G.MonoEnd` preserves adjacency. -/
theorem map_adj (f : G.MonoEnd) {u v : V} (h : G.Adj u v) : G.Adj (f u) (f v) := f.map_rel' h

/-- Extensionality for `G.MonoEnd`. -/
@[ext] theorem ext {f g : G.MonoEnd} (h : ∀ v, f v = g v) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma coe_toHom (f : G.MonoEnd) : ⇑f.toHom = f := rfl

@[simp, grind =] lemma coe_toRelHom (f : G.MonoEnd) : ⇑f.toRelHom = f := rfl

/-- Composition monoid instance on `G.MonoEnd` (`(f * g) v = f (g v)`). -/
instance instMonoid : Monoid G.MonoEnd where
  one := ⟨Hom.id, Function.injective_id⟩
  mul f g := ⟨f.toHom.comp g.toHom, f.injective.comp g.injective⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- `G.MonoEnd` is inhabited by `1`. -/
instance instInhabited : Inhabited G.MonoEnd := ⟨1⟩

@[simp] lemma one_apply (v : V) : (1 : G.MonoEnd) v = v := rfl

@[simp, grind =] lemma mul_apply (f g : G.MonoEnd) (v : V) : (f * g) v = f (g v) := rfl

@[simp, grind =]
lemma pow_apply (f : G.MonoEnd) (n : ℕ) (v : V) : (f ^ n) v = (f : V → V)^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply, ih, Function.iterate_succ_apply]

/-- `G.MonoEnd` is left-cancellative under `(f * g) v = f (g v)` (`prop:sg_mono_epi_cancel`). -/
instance instIsLeftCancelMul : IsLeftCancelMul G.MonoEnd where
  mul_left_cancel f _ _ heq := ext fun v ↦ f.injective (DFunLike.congr_fun heq v)

end MonoEnd

/-- The monoid of *epimorphic (surjective) endomorphisms* of a simple graph `G`
(`def:sg_mono_epi_end`). -/
structure EpiEnd (G : SimpleGraph V) extends G →g G where
  /-- Surjectivity of the underlying vertex map. -/
  surjective' : Function.Surjective toFun

namespace EpiEnd

variable {G : SimpleGraph V}

/-- `FunLike` instance on `G.EpiEnd`. -/
instance instFunLike : FunLike G.EpiEnd V V where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact RelHom.coe_fn_injective h

/-- `HomClass` instance on `G.EpiEnd`. -/
instance instHomClass : HomClass G.EpiEnd G G where
  map_rel f _ _ h := f.map_rel' h

/-- Underlying graph endomorphism `G →g G` of `f : G.EpiEnd`. -/
def toHom (f : G.EpiEnd) : G →g G := f.toRelHom

/-- Every `f : G.EpiEnd` is surjective on vertices. -/
theorem surjective (f : G.EpiEnd) : Function.Surjective f := f.surjective'

/-- Every `f : G.EpiEnd` preserves adjacency. -/
theorem map_adj (f : G.EpiEnd) {u v : V} (h : G.Adj u v) : G.Adj (f u) (f v) := f.map_rel' h

/-- Extensionality for `G.EpiEnd`. -/
@[ext] theorem ext {f g : G.EpiEnd} (h : ∀ v, f v = g v) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma coe_toHom (f : G.EpiEnd) : ⇑f.toHom = f := rfl

@[simp, grind =] lemma coe_toRelHom (f : G.EpiEnd) : ⇑f.toRelHom = f := rfl

/-- Composition monoid instance on `G.EpiEnd` (`(f * g) v = f (g v)`). -/
instance instMonoid : Monoid G.EpiEnd where
  one := ⟨Hom.id, Function.surjective_id⟩
  mul f g := ⟨f.toHom.comp g.toHom, f.surjective.comp g.surjective⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-- `G.EpiEnd` is inhabited by `1`. -/
instance instInhabited : Inhabited G.EpiEnd := ⟨1⟩

@[simp] lemma one_apply (v : V) : (1 : G.EpiEnd) v = v := rfl

@[simp, grind =] lemma mul_apply (f g : G.EpiEnd) (v : V) : (f * g) v = f (g v) := rfl

@[simp, grind =]
lemma pow_apply (f : G.EpiEnd) (n : ℕ) (v : V) : (f ^ n) v = (f : V → V)^[n] v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [pow_succ, mul_apply, ih, Function.iterate_succ_apply]

/-- `G.EpiEnd` is right-cancellative under `(f * g) v = f (g v)` (`prop:sg_mono_epi_cancel`). -/
instance instIsRightCancelMul : IsRightCancelMul G.EpiEnd where
  mul_right_cancel f _ _ heq := ext fun y ↦ by
    obtain ⟨x, rfl⟩ := f.surjective y
    exact DFunLike.congr_fun heq x

end EpiEnd

/-- Forget surjectivity to embed `G.Bimorphism` into `G.MonoEnd` as a submonoid
(`prop:sg_mono_epi_cancel`). -/
def Bimorphism.toMonoEnd (G : SimpleGraph V) : G.Bimorphism →* G.MonoEnd where
  toFun α := ⟨α.toHom, α.injective⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma Bimorphism.toMonoEnd_apply {G : SimpleGraph V} (α : G.Bimorphism) (v : V) :
    Bimorphism.toMonoEnd G α v = α v := rfl

/-- `Bimorphism.toMonoEnd G` is injective. -/
theorem Bimorphism.toMonoEnd_injective (G : SimpleGraph V) :
    Function.Injective (Bimorphism.toMonoEnd G) :=
  fun _ _ h ↦ Bimorphism.ext fun v ↦ DFunLike.congr_fun h v

/-- Forget injectivity to embed `G.Bimorphism` into `G.EpiEnd` as a submonoid
(`prop:sg_mono_epi_cancel`). -/
def Bimorphism.toEpiEnd (G : SimpleGraph V) : G.Bimorphism →* G.EpiEnd where
  toFun α := ⟨α.toHom, α.surjective⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma Bimorphism.toEpiEnd_apply {G : SimpleGraph V} (α : G.Bimorphism) (v : V) :
    Bimorphism.toEpiEnd G α v = α v := rfl

/-- `Bimorphism.toEpiEnd G` is injective. -/
theorem Bimorphism.toEpiEnd_injective (G : SimpleGraph V) :
    Function.Injective (Bimorphism.toEpiEnd G) :=
  fun _ _ h ↦ Bimorphism.ext fun v ↦ DFunLike.congr_fun h v

/-- Sharpness of one-sided cancellation (`prop:sg_mono_epi_cancel`): `MonoEnd (⊥ : SimpleGraph ℕ)`
is not right-cancellative. -/
theorem not_isRightCancelMul_monoEnd_bot_nat :
    ¬ IsRightCancelMul (MonoEnd (⊥ : SimpleGraph ℕ)) := by
  classical
  intro hrc
  let f : MonoEnd (⊥ : SimpleGraph ℕ) :=
    ⟨⟨fun n ↦ n + 2, False.elim⟩, fun a b (hab : a + 2 = b + 2) ↦ by omega⟩
  let h : MonoEnd (⊥ : SimpleGraph ℕ) := ⟨⟨Equiv.swap 0 1, False.elim⟩, (Equiv.swap 0 1).injective⟩
  have heq : (1 : MonoEnd (⊥ : SimpleGraph ℕ)) * f = h * f := by
    ext n
    change n + 2 = Equiv.swap 0 1 (n + 2)
    have h0 : n + 2 ≠ 0 := by omega
    have h1 : n + 2 ≠ 1 := by omega
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have h1 : (1 : MonoEnd (⊥ : SimpleGraph ℕ)) = h := mul_right_cancel heq
  have h0 : (0 : ℕ) = Equiv.swap 0 1 0 := DFunLike.congr_fun h1 0
  simp at h0

/-- Sharpness of one-sided cancellation (`prop:sg_mono_epi_cancel`): `EpiEnd (⊥ : SimpleGraph ℕ)`
is not left-cancellative. -/
theorem not_isLeftCancelMul_epiEnd_bot_nat :
    ¬ IsLeftCancelMul (EpiEnd (⊥ : SimpleGraph ℕ)) := by
  classical
  intro hlc
  let p : EpiEnd (⊥ : SimpleGraph ℕ) :=
    ⟨⟨fun n ↦ n - 1, False.elim⟩, fun n ↦ ⟨n + 1, Nat.add_sub_cancel n 1⟩⟩
  let h : EpiEnd (⊥ : SimpleGraph ℕ) := ⟨⟨Equiv.swap 0 1, False.elim⟩, (Equiv.swap 0 1).surjective⟩
  have heq : p * (1 : EpiEnd (⊥ : SimpleGraph ℕ)) = p * h := by
    ext n
    change n - 1 = Equiv.swap 0 1 n - 1
    rcases n with _ | _ | n
    · decide
    · decide
    · have h0 : n + 2 ≠ 0 := by omega
      have h1 : n + 2 ≠ 1 := by omega
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have h1 : (1 : EpiEnd (⊥ : SimpleGraph ℕ)) = h := mul_left_cancel heq
  have h0 : (0 : ℕ) = Equiv.swap 0 1 0 := DFunLike.congr_fun h1 0
  simp at h0

end MonoAndEpiEnd

/-! ### 3. Bimorphism Equivalence, Rigidity, Finite Coincidence & Connected-to-Acyclic Theorem -/

section EquivalenceAndRigidity

variable {V W X : Type*}

/-- Two simple graphs `G` and `H` are *bimorphism-equivalent* if there exist bijective graph
homomorphisms in both directions (`def:sg_bimorphism_equiv_rigid`). -/
def BimorphismEquiv (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (G.BiHom H) ∧ Nonempty (H.BiHom G)

lemma bimorphismEquiv_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.BimorphismEquiv H = (Nonempty (G.BiHom H) ∧ Nonempty (H.BiHom G)) := rfl

@[simp, grind =] lemma bimorphismEquiv_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    G.BimorphismEquiv H ↔ Nonempty (G.BiHom H) ∧ Nonempty (H.BiHom G) := Iff.rfl

/-- Reflexivity of `BimorphismEquiv` (`prop:sg_bimorphism_equiv_basic`). -/
@[refl] theorem BimorphismEquiv.refl (G : SimpleGraph V) : G.BimorphismEquiv G :=
  ⟨⟨BiHom.refl G⟩, ⟨BiHom.refl G⟩⟩

/-- Symmetry of `BimorphismEquiv` (`prop:sg_bimorphism_equiv_basic`). -/
@[symm] theorem BimorphismEquiv.symm {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.BimorphismEquiv H) : H.BimorphismEquiv G := ⟨h.2, h.1⟩

/-- Transitivity of `BimorphismEquiv` (`prop:sg_bimorphism_equiv_basic`). -/
theorem BimorphismEquiv.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
    (h₁ : G.BimorphismEquiv H) (h₂ : H.BimorphismEquiv K) : G.BimorphismEquiv K := by
  rcases h₁ with ⟨⟨α₁⟩, ⟨β₁⟩⟩
  rcases h₂ with ⟨⟨α₂⟩, ⟨β₂⟩⟩
  exact ⟨⟨α₂.comp α₁⟩, ⟨β₁.comp β₂⟩⟩

/-- Isomorphic simple graphs are bimorphism-equivalent (`prop:sg_bimorphism_equiv_basic`). -/
theorem BimorphismEquiv.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.BimorphismEquiv H := ⟨⟨e.toBiHom⟩, ⟨e.symm.toBiHom⟩⟩

/-- A graph is rigid iff every automorphism equals `1`. -/
theorem isRigid_iff_forall_eq_one (G : SimpleGraph V) : G.IsRigid ↔ ∀ φ : G ≃g G, φ = 1 :=
  Iff.rfl

/-- A graph is rigid iff its automorphism group `G ≃g G` is a subsingleton. -/
theorem isRigid_iff_subsingleton (G : SimpleGraph V) : G.IsRigid ↔ Subsingleton (G ≃g G) :=
  ⟨fun h ↦ ⟨fun φ ψ ↦ (h φ).trans (h ψ).symm⟩, fun h φ ↦ @Subsingleton.elim _ h φ 1⟩

/-- A simple graph `G` is *bimorphism-rigid* if its bimorphism monoid `G.Bimorphism` is a
subsingleton (`def:sg_bimorphism_equiv_rigid`). -/
def IsBimorphismRigid (G : SimpleGraph V) : Prop := Subsingleton G.Bimorphism

lemma isBimorphismRigid_def (G : SimpleGraph V) :
    G.IsBimorphismRigid = Subsingleton G.Bimorphism := rfl

@[simp, grind =] lemma isBimorphismRigid_iff (G : SimpleGraph V) :
    G.IsBimorphismRigid ↔ Subsingleton G.Bimorphism := Iff.rfl

/-- A graph is bimorphism-rigid iff every bimorphism equals `1`. -/
theorem isBimorphismRigid_iff_forall_eq_one (G : SimpleGraph V) :
    G.IsBimorphismRigid ↔ ∀ α : G.Bimorphism, α = 1 :=
  ⟨fun h α ↦ @Subsingleton.elim _ h α 1, fun h ↦ ⟨fun α β ↦ (h α).trans (h β).symm⟩⟩

/-- Every bimorphism-rigid graph is rigid (`prop:sg_bimorphism_equiv_basic`). -/
theorem IsBimorphismRigid.isRigid {G : SimpleGraph V} (h : G.IsBimorphismRigid) : G.IsRigid :=
  (isRigid_iff_subsingleton G).mpr
    (@Function.Injective.subsingleton _ _ _ (Iso.toBimorphismHom_injective G) h)

/-- Graph isomorphism invariance of `IsBimorphismRigid` (`prop:sg_bimorphism_equiv_basic`). -/
theorem Iso.isBimorphismRigid_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsBimorphismRigid ↔ H.IsBimorphismRigid :=
  e.bimorphismMulEquiv.toEquiv.subsingleton_congr

end EquivalenceAndRigidity

section FiniteCoincidence

variable {V W : Type*}

/-- On a finite vertex type, every bimorphism of `G` has finite order in `G.Bimorphism` and is
therefore a graph automorphism (`thm:sg_bimorphism_finite_aut`). -/
def Bimorphism.toIsoOfFinite [Finite V] (G : SimpleGraph V) (α : G.Bimorphism) : G ≃g G :=
  α.toIso fun {u v} hadj ↦ by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ α ^ n)
    have hex : ∃ d : ℕ, α ^ d * α = 1 := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · refine ⟨j - i - 1, ?_⟩
        have hj : j = i + (j - i - 1 + 1) := by omega
        have hpow : α ^ i * 1 = α ^ i * α ^ (j - i - 1 + 1) := by
          rw [mul_one, ← pow_add, ← hj, heq]
        have h1 : (1 : G.Bimorphism) = α ^ (j - i - 1 + 1) := mul_left_cancel hpow
        rw [← pow_succ]; exact h1.symm
      · exact (hij rfl).elim
      · refine ⟨i - j - 1, ?_⟩
        have hi : i = j + (i - j - 1 + 1) := by omega
        have hpow : α ^ j * 1 = α ^ j * α ^ (i - j - 1 + 1) := by
          rw [mul_one, ← pow_add, ← hi, heq.symm]
        have h1 : (1 : G.Bimorphism) = α ^ (i - j - 1 + 1) := mul_left_cancel hpow
        rw [← pow_succ]; exact h1.symm
    obtain ⟨d, hd⟩ := hex
    have hu : (α ^ d) (α u) = u := by
      simpa only [Bimorphism.mul_apply, Bimorphism.one_apply] using DFunLike.congr_fun hd u
    have hv : (α ^ d) (α v) = v := by
      simpa only [Bimorphism.mul_apply, Bimorphism.one_apply] using DFunLike.congr_fun hd v
    have h := (α ^ d).map_adj hadj
    rwa [hu, hv] at h

@[simp, grind =] lemma Bimorphism.toIsoOfFinite_apply [Finite V] (G : SimpleGraph V)
    (α : G.Bimorphism) (v : V) : α.toIsoOfFinite G v = α v := rfl

@[simp, grind =] lemma Bimorphism.toIsoOfFinite_symm_apply [Finite V] (G : SimpleGraph V)
    (α : G.Bimorphism) (v : V) : (α.toIsoOfFinite G).symm v = α.toEquiv.symm v := rfl

/-- On a finite vertex type `V`, the bimorphism monoid `G.Bimorphism` is canonically isomorphic
to the automorphism group `G ≃g G` (`thm:sg_bimorphism_finite_aut`). -/
def bimorphismMulEquivAutOfFinite [Finite V] (G : SimpleGraph V) : G.Bimorphism ≃* (G ≃g G) where
  toFun := Bimorphism.toIsoOfFinite G
  invFun φ := ⟨φ.toBiHom⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

lemma bimorphismMulEquivAutOfFinite_def [Finite V] (G : SimpleGraph V) (α : G.Bimorphism) :
    bimorphismMulEquivAutOfFinite G α = α.toIsoOfFinite G := rfl

@[simp, grind =] lemma bimorphismMulEquivAutOfFinite_apply [Finite V] (G : SimpleGraph V)
    (α : G.Bimorphism) (v : V) : bimorphismMulEquivAutOfFinite G α v = α v := rfl

@[simp, grind =] lemma bimorphismMulEquivAutOfFinite_symm_apply [Finite V] (G : SimpleGraph V)
    (φ : G ≃g G) (v : V) : (bimorphismMulEquivAutOfFinite G).symm φ v = φ v := rfl

/-- On a finite vertex type, bimorphism-rigidity and rigidity coincide
(`thm:sg_bimorphism_finite_aut`). -/
theorem isBimorphismRigid_iff_isRigid_of_finite [Finite V] (G : SimpleGraph V) :
    G.IsBimorphismRigid ↔ G.IsRigid :=
  (bimorphismMulEquivAutOfFinite G).toEquiv.subsingleton_congr.trans
    (isRigid_iff_subsingleton G).symm

/-- On finite vertex types, bimorphism equivalence coincides with graph isomorphism
(`thm:sg_bimorphism_finite_aut`). -/
theorem bimorphismEquiv_iff_nonempty_iso_of_finite [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} : G.BimorphismEquiv H ↔ Nonempty (G ≃g H) := by
  refine ⟨?_, fun ⟨e⟩ ↦ BimorphismEquiv.of_iso e⟩
  rintro ⟨⟨α⟩, ⟨β⟩⟩
  let γ : G ≃g G := Bimorphism.toIsoOfFinite G ⟨β.comp α⟩
  refine ⟨α.toIso fun {u v} hadj ↦ ?_⟩
  have hβ : G.Adj (γ u) (γ v) := β.map_adj hadj
  exact γ.map_adj_iff.mp hβ

end FiniteCoincidence

section ConnectedToAcyclicAndTrees

variable {V W : Type*}

/-- **Connected-to-acyclic injective homomorphism theorem**
(`thm:sg_bihom_preconnected_acyclic`): every injective graph homomorphism from a preconnected
simple graph `G` into an acyclic simple graph `H` reflects adjacency and defines a graph embedding
`G ↪g H`. -/
def Hom.toEmbeddingOfPreconnectedOfIsAcyclic {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (hG : G.Preconnected) (hH : H.IsAcyclic) :
    G ↪g H where
  toEmbedding := ⟨f, hf⟩
  map_rel_iff' {u v} := by
    refine ⟨fun hadj ↦ ?_, f.map_adj⟩
    classical
    obtain ⟨w⟩ := hG u v
    let p : G.Walk u v := w.toPath
    have hp : p.IsPath := w.toPath.property
    have hmap : (p.map f).IsPath := hp.map hf
    have heq : (⟨p.map f, hmap⟩ : H.Path (f u) (f v)) = ⟨hadj.toWalk, hadj.isPath_toWalk⟩ :=
      (hH.subsingleton_path (f u) (f v)).elim _ _
    have hlen : p.length = 1 := by
      have h1 := congrArg (fun q : H.Path (f u) (f v) ↦ q.val.length) heq
      simpa only [Walk.length_map, Walk.length_cons, Walk.length_nil] using h1
    match p, hlen with
    | .cons h .nil, _ => exact h

@[simp, grind =] lemma Hom.toEmbeddingOfPreconnectedOfIsAcyclic_apply {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f) (hG : G.Preconnected)
    (hH : H.IsAcyclic) (v : V) : f.toEmbeddingOfPreconnectedOfIsAcyclic hf hG hH v = f v := rfl

/-- **Connected-to-acyclic bijective homomorphism theorem**
(`thm:sg_bihom_preconnected_acyclic`): every bijective graph homomorphism from a preconnected
simple graph `G` to an acyclic simple graph `H` is a graph isomorphism `G ≃g H`. -/
def BiHom.toIsoOfPreconnectedOfIsAcyclic {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Preconnected) (hH : H.IsAcyclic) (α : G.BiHom H) : G ≃g H :=
  α.toIso fun hadj ↦ (α.toHom.toEmbeddingOfPreconnectedOfIsAcyclic α.injective hG hH).map_adj_iff.mp
    hadj

@[simp, grind =] lemma BiHom.toIsoOfPreconnectedOfIsAcyclic_apply {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Preconnected) (hH : H.IsAcyclic) (α : G.BiHom H) (v : V) :
    α.toIsoOfPreconnectedOfIsAcyclic hG hH v = α v := rfl

@[simp, grind =] lemma BiHom.toIsoOfPreconnectedOfIsAcyclic_symm_apply {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Preconnected) (hH : H.IsAcyclic) (α : G.BiHom H) (w : W) :
    (α.toIsoOfPreconnectedOfIsAcyclic hG hH).symm w = α.toEquiv.symm w := rfl

/-- Between two trees, bijective graph homomorphisms coincide canonically with graph isomorphisms
(`cor:sg_tree_bimorphism`). -/
def IsTree.biHomEquivIso {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsTree) (hH : H.IsTree) :
    G.BiHom H ≃ (G ≃g H) where
  toFun := BiHom.toIsoOfPreconnectedOfIsAcyclic hG.connected.preconnected hH.isAcyclic
  invFun φ := φ.toBiHom
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =] lemma IsTree.biHomEquivIso_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (α : G.BiHom H) (v : V) :
    hG.biHomEquivIso hH α v = α v := rfl

@[simp, grind =] lemma IsTree.biHomEquivIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (φ : G ≃g H) (v : V) :
    (hG.biHomEquivIso hH).symm φ v = φ v := rfl

/-- Two trees are bimorphism-equivalent if and only if they are isomorphic
(`cor:sg_tree_bimorphism`). -/
theorem IsTree.bimorphismEquiv_iff_nonempty_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) : G.BimorphismEquiv H ↔ Nonempty (G ≃g H) :=
  ⟨fun ⟨⟨α⟩, _⟩ ↦ ⟨hG.biHomEquivIso hH α⟩, fun ⟨φ⟩ ↦ BimorphismEquiv.of_iso φ⟩

/-- For any tree `G`, the bimorphism monoid `G.Bimorphism` is canonically isomorphic to the
automorphism group `G ≃g G` (`cor:sg_tree_bimorphism`). -/
def IsTree.bimorphismMulEquivAut {G : SimpleGraph V} (hG : G.IsTree) :
    G.Bimorphism ≃* (G ≃g G) where
  toFun α := α.toBiHom.toIsoOfPreconnectedOfIsAcyclic hG.connected.preconnected hG.isAcyclic
  invFun φ := ⟨φ.toBiHom⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =] lemma IsTree.bimorphismMulEquivAut_apply {G : SimpleGraph V} (hG : G.IsTree)
    (α : G.Bimorphism) (v : V) : hG.bimorphismMulEquivAut α v = α v := rfl

@[simp, grind =] lemma IsTree.bimorphismMulEquivAut_symm_apply {G : SimpleGraph V} (hG : G.IsTree)
    (φ : G ≃g G) (v : V) : hG.bimorphismMulEquivAut.symm φ v = φ v := rfl

/-- A tree is bimorphism-rigid if and only if it is rigid (`cor:sg_tree_bimorphism`). -/
theorem IsTree.isBimorphismRigid_iff_isRigid {G : SimpleGraph V} (hG : G.IsTree) :
    G.IsBimorphismRigid ↔ G.IsRigid :=
  hG.bimorphismMulEquivAut.toEquiv.subsingleton_congr.trans (isRigid_iff_subsingleton G).symm

end ConnectedToAcyclicAndTrees

/-! ### 4. Concrete Witnesses and Hypothesis-Sharpness Counterexamples -/

section NatRayWitness

/-- Every automorphism of the infinite one-way ray `natRayGraph` is the identity
(`prop:sg_nat_ray_rigid`). -/
theorem natRayGraph_aut_eq_one (φ : natRayGraph ≃g natRayGraph) : φ = 1 := by
  have h0 : φ 0 = 0 := by
    have hdeg : natRayGraph.degree (φ 0) = 1 := by
      rw [φ.degree_eq 0, natRayGraph_degree_zero]
    rcases hp : φ 0 with _ | m
    · rfl
    · rw [hp, natRayGraph_degree_succ] at hdeg; omega
  have h1 : φ 1 = 1 := by
    have hadj : natRayGraph.Adj (φ 0) (φ 1) := φ.map_adj_iff.mpr (by simp)
    rw [h0, natRayGraph_adj] at hadj; omega
  have hpair : ∀ n : ℕ, φ n = n ∧ φ (n + 1) = n + 1 := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hadj : natRayGraph.Adj (φ (n + 1)) (φ (n + 1 + 1)) := φ.map_adj_iff.mpr (by simp)
      rw [ih.2, natRayGraph_adj] at hadj
      rcases hadj with hup | hdn
      · exact hup.symm
      · exfalso
        have heq : φ (n + 1 + 1) = φ n := by omega
        have hinj := φ.injective heq
        omega
  ext n
  exact (hpair n).1

/-- The one-way infinite ray `natRayGraph` is rigid (`prop:sg_nat_ray_rigid`). -/
theorem isRigid_natRayGraph : natRayGraph.IsRigid :=
  (isRigid_iff_forall_eq_one natRayGraph).mpr natRayGraph_aut_eq_one

/-- The one-way infinite ray `natRayGraph` is bimorphism-rigid (`prop:sg_nat_ray_rigid`). -/
theorem isBimorphismRigid_natRayGraph : natRayGraph.IsBimorphismRigid :=
  isTree_natRayGraph.isBimorphismRigid_iff_isRigid.mpr isRigid_natRayGraph

/-- The upward shift `n ↦ n + 1` as an injective endomorphism of `natRayGraph`
(`prop:sg_nat_ray_rigid`). -/
def natRayShiftMonoEnd : natRayGraph.MonoEnd where
  toFun n := n + 1
  map_rel' {m n} h := by rw [natRayGraph_adj] at h ⊢; omega
  injective' := Nat.succ_injective

lemma natRayShiftMonoEnd_def (n : ℕ) : natRayShiftMonoEnd n = n + 1 := rfl

@[simp, grind =] lemma natRayShiftMonoEnd_apply (n : ℕ) : natRayShiftMonoEnd n = n + 1 := rfl

/-- The upward shift `natRayShiftMonoEnd` is not the identity endomorphism. -/
theorem natRayShiftMonoEnd_ne_one : natRayShiftMonoEnd ≠ 1 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp at h0

/-- Although `natRayGraph` is bimorphism-rigid, `natRayGraph.MonoEnd` is nontrivial
(`prop:sg_nat_ray_rigid`). -/
theorem nontrivial_monoEnd_natRayGraph : Nontrivial natRayGraph.MonoEnd :=
  ⟨natRayShiftMonoEnd, 1, natRayShiftMonoEnd_ne_one⟩

end NatRayWitness

section NegPairWitness

/-- Disconnected acyclic graph on `ℤ` matching `{2 * k, 2 * k + 1}` for all `k ≤ 0` and leaving all
vertices `x ≥ 2` isolated (`def:sg_neg_pair_graph`). -/
def negPairGraph : SimpleGraph ℤ where
  Adj a b := ∃ k : ℤ, k ≤ 0 ∧ ((a = 2 * k ∧ b = 2 * k + 1) ∨ (a = 2 * k + 1 ∧ b = 2 * k))
  symm := ⟨fun _ _ ⟨k, hk, h⟩ ↦ ⟨k, hk, h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ by omega⟩

lemma negPairGraph_def (a b : ℤ) :
    negPairGraph.Adj a b =
      ∃ k : ℤ, k ≤ 0 ∧ ((a = 2 * k ∧ b = 2 * k + 1) ∨ (a = 2 * k + 1 ∧ b = 2 * k)) := rfl

@[simp, grind =] lemma negPairGraph_adj (a b : ℤ) :
    negPairGraph.Adj a b ↔
      ∃ k : ℤ, k ≤ 0 ∧ ((a = 2 * k ∧ b = 2 * k + 1) ∨ (a = 2 * k + 1 ∧ b = 2 * k)) := Iff.rfl

/-- `negPairGraph` is acyclic (`prop:sg_neg_pair_sharpness`). -/
theorem isAcyclic_negPairGraph : negPairGraph.IsAcyclic :=
  isAcyclic_of_forall_adj_le_eq (fun _ : ℤ ↦ (0 : ℕ)) fun _ _ _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ _ _ ↦ by
    omega

/-- `negPairGraph` is not preconnected (`prop:sg_neg_pair_sharpness`). -/
theorem not_preconnected_negPairGraph : ¬ negPairGraph.Preconnected := by
  intro hpre
  obtain ⟨w⟩ := hpre 2 3
  match w with
  | .cons ⟨_, _, _⟩ _ => omega

/-- The downward shift `x ↦ x - 2` as a bimorphism of `negPairGraph`
(`prop:sg_neg_pair_sharpness`). -/
def negPairShiftBimorphism : negPairGraph.Bimorphism where
  toEquiv := Equiv.subRight (2 : ℤ)
  map_adj' {a b} := by
    rintro ⟨k, hk, h⟩
    simp only [Equiv.subRight_apply]
    exact ⟨k - 1, by omega, by omega⟩

lemma negPairShiftBimorphism_def :
    negPairShiftBimorphism.toEquiv = Equiv.subRight (2 : ℤ) := rfl

@[simp, grind =] lemma negPairShiftBimorphism_apply (x : ℤ) :
    negPairShiftBimorphism x = x - 2 := rfl

@[simp, grind =] lemma negPairShiftBimorphism_symm_apply (x : ℤ) :
    negPairShiftBimorphism.toEquiv.symm x = x + 2 := rfl

/-- `(2, 3)` is a non-edge in `negPairGraph` (`prop:sg_neg_pair_sharpness`). -/
theorem not_negPairGraph_adj_two_three : ¬ negPairGraph.Adj 2 3 := by
  rintro ⟨_, _, _⟩; omega

/-- `negPairShiftBimorphism` sends the non-edge `(2, 3)` to the edge `(0, 1)`
(`prop:sg_neg_pair_sharpness`). -/
theorem negPairGraph_adj_shift_two_three :
    negPairGraph.Adj (negPairShiftBimorphism 2) (negPairShiftBimorphism 3) :=
  ⟨0, le_rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- `negPairShiftBimorphism` is not a unit in `negPairGraph.Bimorphism` (sharpness of
`Preconnected` in `BiHom.toIsoOfPreconnectedOfIsAcyclic`, `prop:sg_neg_pair_sharpness`). -/
theorem not_isUnit_negPairShiftBimorphism : ¬ IsUnit negPairShiftBimorphism := by
  rw [Bimorphism.isUnit_iff_exists_aut]
  rintro ⟨φ, hφ⟩
  have hadj := negPairGraph_adj_shift_two_three
  have h2 : negPairShiftBimorphism 2 = φ 2 := DFunLike.congr_fun hφ.symm 2
  have h3 : negPairShiftBimorphism 3 = φ 3 := DFunLike.congr_fun hφ.symm 3
  rw [h2, h3] at hadj
  exact not_negPairGraph_adj_two_three (φ.map_adj_iff.mp hadj)

/-- `negPairShiftBimorphism` does not come from any automorphism of `negPairGraph`. -/
theorem negPairShiftBimorphism_ne_toBimorphismHom (φ : negPairGraph ≃g negPairGraph) :
    Iso.toBimorphismHom negPairGraph φ ≠ negPairShiftBimorphism :=
  fun h ↦ not_isUnit_negPairShiftBimorphism ((Bimorphism.isUnit_iff_exists_aut _).mpr ⟨φ, h⟩)

/-- `negPairGraph` is not bimorphism-rigid (`prop:sg_neg_pair_sharpness`). -/
theorem not_isBimorphismRigid_negPairGraph : ¬ negPairGraph.IsBimorphismRigid := by
  rw [isBimorphismRigid_iff_forall_eq_one]
  intro h
  exact not_isUnit_negPairShiftBimorphism (h negPairShiftBimorphism ▸ isUnit_one)

end NegPairWitness

section HalfChordLineWitness

/-- Connected infinite graph on `ℤ` with unit-step edges `|a - b| = 1` everywhere and length-`2`
chords `|a - b| = 2` on the non-positive half-line `a ≤ 0 ∧ b ≤ 0` (`def:sg_half_chord_graph`). -/
def halfChordLineGraph : SimpleGraph ℤ where
  Adj a b := |a - b| = 1 ∨ (a ≤ 0 ∧ b ≤ 0 ∧ |a - b| = 2)
  symm := ⟨fun a b h ↦ by
    rw [abs_sub_comm] at h
    rcases h with h1 | ⟨ha, hb, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hb, ha, h2⟩⟩
  loopless := ⟨fun a h ↦ by simp at h⟩

lemma halfChordLineGraph_def (a b : ℤ) :
    halfChordLineGraph.Adj a b = (|a - b| = 1 ∨ (a ≤ 0 ∧ b ≤ 0 ∧ |a - b| = 2)) := rfl

@[simp, grind =] lemma halfChordLineGraph_adj (a b : ℤ) :
    halfChordLineGraph.Adj a b ↔ |a - b| = 1 ∨ (a ≤ 0 ∧ b ≤ 0 ∧ |a - b| = 2) := Iff.rfl

private lemma halfChordLineGraph_adj_iff_linear (a b : ℤ) :
    halfChordLineGraph.Adj a b ↔
      (a - b = 1 ∨ b - a = 1) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ (a - b = 2 ∨ b - a = 2)) := by
  rw [halfChordLineGraph_adj]
  have h1 : |a - b| = 1 ↔ a - b = 1 ∨ b - a = 1 := by rw [abs_eq (by omega)]; omega
  have h2 : |a - b| = 2 ↔ a - b = 2 ∨ b - a = 2 := by rw [abs_eq (by omega)]; omega
  rw [h1, h2]

private lemma halfChordLineGraph_reachable_zero (n : ℤ) : halfChordLineGraph.Reachable 0 n := by
  induction n using Int.induction_on with
  | zero => exact Reachable.rfl
  | succ k ih =>
    exact ih.trans (Adj.reachable ((halfChordLineGraph_adj_iff_linear _ _).mpr (by omega)))
  | pred k ih =>
    exact ih.trans (Adj.reachable ((halfChordLineGraph_adj_iff_linear _ _).mpr (by omega)))

/-- `halfChordLineGraph` is connected (`prop:sg_half_chord_sharpness`). -/
theorem connected_halfChordLineGraph : halfChordLineGraph.Connected where
  preconnected a b :=
    (halfChordLineGraph_reachable_zero a).symm.trans (halfChordLineGraph_reachable_zero b)
  nonempty := ⟨0⟩

/-- `halfChordLineGraph` contains the triangle `(-2) - (-1) - 0 - (-2)` and is therefore not
acyclic (`prop:sg_half_chord_sharpness`). -/
theorem not_isAcyclic_halfChordLineGraph : ¬ halfChordLineGraph.IsAcyclic := by
  intro hacyc
  have h1 : halfChordLineGraph.Adj (-2) (-1) :=
    (halfChordLineGraph_adj_iff_linear _ _).mpr (by omega)
  have h2 : halfChordLineGraph.Adj (-1) 0 :=
    (halfChordLineGraph_adj_iff_linear _ _).mpr (by omega)
  have h3 : halfChordLineGraph.Adj 0 (-2) :=
    (halfChordLineGraph_adj_iff_linear _ _).mpr (by omega)
  let c : halfChordLineGraph.Walk (-2) (-2) := .cons h1 (.cons h2 (.cons h3 .nil))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, by simp⟩
    rw [Walk.isPath_def]
    simp
  exact hacyc c hc

/-- The downward unit shift `x ↦ x - 1` as a bimorphism of `halfChordLineGraph`
(`prop:sg_half_chord_sharpness`). -/
def halfChordShiftBimorphism : halfChordLineGraph.Bimorphism where
  toEquiv := Equiv.subRight (1 : ℤ)
  map_adj' {a b} hadj := by
    rw [halfChordLineGraph_adj_iff_linear] at hadj
    simp only [Equiv.subRight_apply]
    exact (halfChordLineGraph_adj_iff_linear _ _).mpr (by omega)

lemma halfChordShiftBimorphism_def :
    halfChordShiftBimorphism.toEquiv = Equiv.subRight (1 : ℤ) := rfl

@[simp, grind =] lemma halfChordShiftBimorphism_apply (x : ℤ) :
    halfChordShiftBimorphism x = x - 1 := rfl

@[simp, grind =] lemma halfChordShiftBimorphism_symm_apply (x : ℤ) :
    halfChordShiftBimorphism.toEquiv.symm x = x + 1 := rfl

/-- `(-1, 1)` is a non-edge in `halfChordLineGraph` (`prop:sg_half_chord_sharpness`). -/
theorem not_halfChordLineGraph_adj_neg_one_one : ¬ halfChordLineGraph.Adj (-1) 1 := by
  rw [halfChordLineGraph_adj_iff_linear]; omega

/-- `halfChordShiftBimorphism` maps the non-edge `(-1, 1)` to the edge `(-2, 0)`
(`prop:sg_half_chord_sharpness`). -/
theorem halfChordLineGraph_adj_shift_neg_one_one :
    halfChordLineGraph.Adj (halfChordShiftBimorphism (-1)) (halfChordShiftBimorphism 1) := by
  rw [halfChordShiftBimorphism_apply, halfChordShiftBimorphism_apply]
  exact (halfChordLineGraph_adj_iff_linear _ _).mpr (by omega)

/-- `halfChordShiftBimorphism` is not a unit in `halfChordLineGraph.Bimorphism`
(`prop:sg_half_chord_sharpness`). -/
theorem not_isUnit_halfChordShiftBimorphism : ¬ IsUnit halfChordShiftBimorphism := by
  rw [Bimorphism.isUnit_iff_exists_aut]
  rintro ⟨φ, hφ⟩
  have hadj := halfChordLineGraph_adj_shift_neg_one_one
  have h1 : halfChordShiftBimorphism (-1) = φ (-1) := DFunLike.congr_fun hφ.symm (-1)
  have h2 : halfChordShiftBimorphism 1 = φ 1 := DFunLike.congr_fun hφ.symm 1
  rw [h1, h2] at hadj
  exact not_halfChordLineGraph_adj_neg_one_one (φ.map_adj_iff.mp hadj)

/-- `halfChordShiftBimorphism` does not come from any automorphism of `halfChordLineGraph`. -/
theorem halfChordShiftBimorphism_ne_toBimorphismHom
    (φ : halfChordLineGraph ≃g halfChordLineGraph) :
    Iso.toBimorphismHom halfChordLineGraph φ ≠ halfChordShiftBimorphism :=
  fun h ↦ not_isUnit_halfChordShiftBimorphism ((Bimorphism.isUnit_iff_exists_aut _).mpr ⟨φ, h⟩)

/-- `halfChordLineGraph` is not bimorphism-rigid (`prop:sg_half_chord_sharpness`). -/
theorem not_isBimorphismRigid_halfChordLineGraph : ¬ halfChordLineGraph.IsBimorphismRigid := by
  rw [isBimorphismRigid_iff_forall_eq_one]
  intro h
  exact not_isUnit_halfChordShiftBimorphism (h halfChordShiftBimorphism ▸ isUnit_one)

private lemma halfChordLineGraph_exists_triangle_iff (x : ℤ) :
    (∃ y z : ℤ, halfChordLineGraph.Adj x y ∧ halfChordLineGraph.Adj y z ∧
      halfChordLineGraph.Adj x z) ↔ x ≤ 0 := by
  simp only [halfChordLineGraph_adj_iff_linear]
  refine ⟨fun ⟨_, _, _, _, _⟩ ↦ by omega, fun hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact ⟨-1, -2, by omega, by omega, by omega⟩
  · rcases eq_or_lt_of_le (Int.le_sub_one_of_lt hlt) with rfl | _
    · exact ⟨0, -2, by omega, by omega, by omega⟩
    · exact ⟨x + 1, x + 2, by omega, by omega, by omega⟩

private lemma halfChordLineGraph_aut_le_zero_iff (φ : halfChordLineGraph ≃g halfChordLineGraph)
    (x : ℤ) : φ x ≤ 0 ↔ x ≤ 0 := by
  rw [← halfChordLineGraph_exists_triangle_iff, ← halfChordLineGraph_exists_triangle_iff]
  refine ⟨fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨φ.symm y, φ.symm z,
      φ.map_adj_iff.mp (by simpa using h1), φ.map_adj_iff.mp (by simpa using h2),
      φ.map_adj_iff.mp (by simpa using h3)⟩,
    fun ⟨y, z, h1, h2, h3⟩ ↦
      ⟨φ y, φ z, φ.map_adj_iff.mpr h1, φ.map_adj_iff.mpr h2, φ.map_adj_iff.mpr h3⟩⟩

/-- Every automorphism of `halfChordLineGraph` is the identity (`prop:sg_half_chord_sharpness`). -/
theorem halfChordLineGraph_aut_eq_one (φ : halfChordLineGraph ≃g halfChordLineGraph) :
    φ = 1 := by
  have hle : ∀ x : ℤ, φ x ≤ 0 ↔ x ≤ 0 := halfChordLineGraph_aut_le_zero_iff φ
  have hpos : ∀ x : ℤ, 0 < φ x ↔ 0 < x := fun x ↦ by rw [← not_le, ← not_le, hle]
  have h01 : φ 0 = 0 ∧ φ 1 = 1 := by
    have hadj01 : halfChordLineGraph.Adj (φ 0) (φ 1) :=
      φ.map_adj_iff.mpr ((halfChordLineGraph_adj_iff_linear _ _).mpr (by omega))
    rw [halfChordLineGraph_adj_iff_linear] at hadj01
    have h0_le : φ 0 ≤ 0 := (hle 0).mpr le_rfl
    have h1_pos : 0 < φ 1 := (hpos 1).mpr zero_lt_one
    omega
  have hnonneg : ∀ k : ℕ, φ (k : ℤ) = (k : ℤ) ∧ φ ((k : ℤ) + 1) = (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero => simpa using h01
    | succ k ih =>
      have hk1 : ((↑(k + 1) : ℤ)) = (k : ℤ) + 1 := by omega
      have hk2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by omega
      rw [hk1, hk2]
      refine ⟨ih.2, ?_⟩
      have hadj : halfChordLineGraph.Adj (φ ((k : ℤ) + 1)) (φ ((k : ℤ) + 2)) :=
        φ.map_adj_iff.mpr ((halfChordLineGraph_adj_iff_linear _ _).mpr (by omega))
      rw [ih.2, halfChordLineGraph_adj_iff_linear] at hadj
      have hne : φ ((k : ℤ) + 2) ≠ (k : ℤ) := fun heq ↦ by
        have := φ.injective (heq.trans ih.1.symm); omega
      omega
  have hneg1 : φ (-1) = -1 := by
    have hadj0 : halfChordLineGraph.Adj 0 (φ (-1)) := by
      have h := φ.map_adj_iff.mpr ((halfChordLineGraph_adj_iff_linear 0 (-1)).mpr (by omega))
      rwa [h01.1] at h
    rw [halfChordLineGraph_adj_iff_linear] at hadj0
    have hneg1_le : φ (-1) ≤ 0 := (hle (-1)).mpr (by omega)
    have hcand : φ (-1) = -1 ∨ φ (-1) = -2 := by omega
    refine hcand.resolve_right fun hbad ↦ ?_
    have mk_eq : ∀ y : ℤ, halfChordLineGraph.Adj (-2) y → y ≠ 0 → ¬ halfChordLineGraph.Adj 0 y →
        φ.symm y = -3 := fun y hy hy0 hn0 ↦ by
      have hy' : halfChordLineGraph.Adj (-1) (φ.symm y) :=
        φ.map_adj_iff.mp (by simpa [hbad] using hy)
      have hy0' : φ.symm y ≠ 0 := fun h ↦ hy0 (by simpa [h01.1] using congrArg φ h)
      have hn0' : ¬ halfChordLineGraph.Adj 0 (φ.symm y) := fun h ↦
        hn0 (by simpa [h01.1] using φ.map_adj_iff.mpr h)
      rw [halfChordLineGraph_adj_iff_linear] at hy' hn0'
      omega
    have e3 := mk_eq (-3) ((halfChordLineGraph_adj_iff_linear _ _).mpr (by omega)) (by omega)
      (by rw [halfChordLineGraph_adj_iff_linear]; omega)
    have e4 := mk_eq (-4) ((halfChordLineGraph_adj_iff_linear _ _).mpr (by omega)) (by omega)
      (by rw [halfChordLineGraph_adj_iff_linear]; omega)
    have h34 := φ.symm.injective (e3.trans e4.symm)
    omega
  have hneg : ∀ m : ℕ,
      φ (2 - (m : ℤ)) = 2 - (m : ℤ) ∧ φ (1 - (m : ℤ)) = 1 - (m : ℤ) ∧
        φ (-(m : ℤ)) = -(m : ℤ) ∧ φ (-(m : ℤ) - 1) = -(m : ℤ) - 1 := by
    intro m
    induction m with
    | zero =>
      exact ⟨by simpa using (hnonneg 2).1, by simpa using h01.2, by simpa using h01.1,
        by simpa using hneg1⟩
    | succ m ih =>
      obtain ⟨ih2, ih1, ih0, ihm1⟩ := ih
      have e1 : (2 - (↑(m + 1) : ℤ)) = 1 - (m : ℤ) := by omega
      have e2 : (1 - (↑(m + 1) : ℤ)) = -(m : ℤ) := by omega
      have e3 : (-(↑(m + 1) : ℤ)) = -(m : ℤ) - 1 := by omega
      have e4 : -(m : ℤ) - 1 - 1 = -(m : ℤ) - 2 := by omega
      rw [e1, e2, e3, e4]
      refine ⟨ih1, ih0, ihm1, ?_⟩
      have hadj : halfChordLineGraph.Adj (φ (-(m : ℤ))) (φ (-(m : ℤ) - 2)) :=
        φ.map_adj_iff.mpr ((halfChordLineGraph_adj_iff_linear _ _).mpr (by omega))
      rw [ih0, halfChordLineGraph_adj_iff_linear] at hadj
      have hne_m1 : φ (-(m : ℤ) - 2) ≠ -(m : ℤ) - 1 := fun h ↦ by
        have := φ.injective (h.trans ihm1.symm); omega
      have hne_1 : φ (-(m : ℤ) - 2) ≠ 1 - (m : ℤ) := fun h ↦ by
        have := φ.injective (h.trans ih1.symm); omega
      have hne_2 : φ (-(m : ℤ) - 2) ≠ 2 - (m : ℤ) := fun h ↦ by
        have := φ.injective (h.trans ih2.symm); omega
      omega
  ext x
  rcases le_or_gt 0 x with hx | hx
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    exact (hnonneg k).1
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, x = -(k : ℤ) - 1 := ⟨Int.toNat (-x - 1), by omega⟩
    rw [hk]
    exact (hneg k).2.2.2

/-- `halfChordLineGraph` is rigid (`∀ e : halfChordLineGraph ≃g halfChordLineGraph, e = Iso.refl`),
establishing simultaneous sharpness of `[Finite V]` in `isBimorphismRigid_iff_isRigid_of_finite`
and of `IsTree` in `IsTree.isBimorphismRigid_iff_isRigid` (`prop:sg_half_chord_sharpness`). -/
theorem isRigid_halfChordLineGraph : halfChordLineGraph.IsRigid :=
  (isRigid_iff_forall_eq_one halfChordLineGraph).mpr halfChordLineGraph_aut_eq_one

end HalfChordLineWitness

end SimpleGraph
