/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.DoubleCover
public import Mathlib.Algebra.Order.Group.End

import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components
import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound

/-!
# Automorphism Group and Stability of Bipartite Double Covers

This module develops the automorphism and stability theory of Mathlib's canonical bipartite double
cover `SimpleGraph.bipartiteDoubleCover`: twin-free graphs, the canonical involution and canonical
automorphism subgroup `SimpleGraph.canonicalDoubleCoverAut`, bipartition-preserving pair
automorphisms `(g₁, g₂)`, Weichsel's connectivity theorem, the splitting lemma for twin-free
graphs, and the orbit structure of `⟨(g₁, g₂), τ⟩`.

## Main declarations

* `SimpleGraph.HasTwins`, `SimpleGraph.IsTwinFree`: twins and twin-free graphs.
* `SimpleGraph.bipartiteDoubleCoverSwap`, `SimpleGraph.autToBipartiteDoubleCover`,
  `SimpleGraph.canonicalDoubleCoverAut`, `SimpleGraph.canonicalDoubleCoverAutMulEquiv`,
  `SimpleGraph.IsStable`: the canonical involution `τ`, `Aut(G) × ⟨τ⟩`, and graph stability.
* `SimpleGraph.IsDoubleCoverPairAut`, `SimpleGraph.doubleCoverPairAut`,
  `SimpleGraph.not_isStable_of_hasTwins`, `SimpleGraph.not_isStable_of_not_preconnected`,
  `SimpleGraph.not_isStable_of_not_connected`: pair automorphisms and basic instability criteria.
* `SimpleGraph.connected_bipartiteDoubleCover_iff`, `SimpleGraph.bipartiteDoubleCover_aut_decomp`,
  `SimpleGraph.not_isStable_iff_exists_pairAut`, `SimpleGraph.isStable_completeGraph`: Weichsel's
  theorem, instability characterization for connected nonbipartite graphs, and `K_n` (`n ≥ 3`).
* `SimpleGraph.permSubgroupSupport`, `SimpleGraph.IsDoubleCoverPairAut.neighborSet_inter_fixed`,
  `SimpleGraph.IsDoubleCoverPairAut.not_adj_inv_mul`,
  `SimpleGraph.IsDoubleCoverPairAut.eq_one_iff_of_isTwinFree`,
  `SimpleGraph.IsDoubleCoverPairAut.orderOf_eq_of_isTwinFree`,
  `SimpleGraph.IsDoubleCoverPairAut.four_le_encard_support_of_isTwinFree`,
  `SimpleGraph.IsDoubleCoverPairAut.four_le_ncard_support_of_isTwinFree`: subgroup support and
  the splitting lemma on twin-free graphs.
* `SimpleGraph.orbit_doubleCoverPairGroup_inl`, `SimpleGraph.orbit_doubleCoverPairGroup_inr`,
  `SimpleGraph.IsDoubleCoverPairAut.exists_mem_closure_apply_inl`: orbit correspondence.
* Witnesses: `isStable_completeGraph_fin_four`, `not_isStable_completeGraph_fin_two`,
  `not_isStable_bot_fin_two`, `hasTwins_bot_fin_two`, `isTwinFree_completeGraph_fin_two`,
  `connected_bipartiteDoubleCover_completeGraph_fin_three`,
  `not_connected_bipartiteDoubleCover_pathGraph_three`.

## References

* Bartłomiej Bychawski, Ademir Hujdurović, Đorđe Mitrović, Gabriel Verret, *Asymptotical results
  on the automorphism groups of canonical double cover of graphs*, arXiv:2610.30373 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Twins and Twin-Free Graphs -/

section Twins

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` has twins if there exist two distinct vertices with the same open
neighborhood. -/
def HasTwins (G : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ G.neighborSet u = G.neighborSet v

/-- Definitional unfolding of `SimpleGraph.HasTwins`. -/
lemma hasTwins_def (G : SimpleGraph V) :
    G.HasTwins = ∃ u v : V, u ≠ v ∧ G.neighborSet u = G.neighborSet v := rfl

/-- A simple graph has twins if and only if two distinct vertices share the same neighbor set. -/
@[grind =]
theorem hasTwins_iff {G : SimpleGraph V} :
    G.HasTwins ↔ ∃ u v : V, u ≠ v ∧ G.neighborSet u = G.neighborSet v := .rfl

/-- Two vertices with the same open neighborhood in a simple graph cannot be adjacent. -/
theorem not_adj_of_neighborSet_eq {u v : V} (h : G.neighborSet u = G.neighborSet v) :
    ¬ G.Adj u v := fun hadj ↦
  G.irrefl ((Set.ext_iff.mp h v).mp hadj)

/-- A simple graph `G` is twin-free if no two distinct vertices have the same open neighborhood. -/
def IsTwinFree (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, G.neighborSet u = G.neighborSet v → u = v

/-- Definitional unfolding of `SimpleGraph.IsTwinFree`. -/
lemma isTwinFree_def (G : SimpleGraph V) :
    G.IsTwinFree = ∀ ⦃u v : V⦄, G.neighborSet u = G.neighborSet v → u = v := rfl

/-- A simple graph is twin-free if and only if equal neighbor sets force vertex equality. -/
@[grind =]
theorem isTwinFree_iff {G : SimpleGraph V} :
    G.IsTwinFree ↔ ∀ ⦃u v : V⦄, G.neighborSet u = G.neighborSet v → u = v := .rfl

/-- Having twins is the negation of being twin-free. -/
theorem hasTwins_iff_not_isTwinFree (G : SimpleGraph V) : G.HasTwins ↔ ¬ G.IsTwinFree := by
  rw [hasTwins_iff, isTwinFree_iff]; push Not
  exact ⟨fun ⟨u, v, hne, heq⟩ ↦ ⟨u, v, heq, hne⟩, fun ⟨u, v, heq, hne⟩ ↦ ⟨u, v, hne, heq⟩⟩

/-- Being twin-free is the negation of having twins. -/
theorem isTwinFree_iff_not_hasTwins (G : SimpleGraph V) : G.IsTwinFree ↔ ¬ G.HasTwins := by
  rw [hasTwins_iff_not_isTwinFree, not_not]

private lemma neighborSet_eq_iff_of_iso (e : G ≃g H) (u v : V) :
    H.neighborSet (e u) = H.neighborSet (e v) ↔ G.neighborSet u = G.neighborSet v := by
  constructor <;> intro h <;> ext w
  · simpa [mem_neighborSet, e.map_rel_iff] using Set.ext_iff.mp h (e w)
  · simpa [mem_neighborSet, ← e.map_rel_iff] using Set.ext_iff.mp h (e.symm w)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTwinFree`. -/
theorem Iso.isTwinFree_iff (e : G ≃g H) : G.IsTwinFree ↔ H.IsTwinFree := by
  refine ⟨fun hG x y hxy ↦ ?_,
    fun hH u v huv ↦ e.injective (hH ((neighborSet_eq_iff_of_iso e u v).mpr huv))⟩
  have h' : G.neighborSet (e.symm x) = G.neighborSet (e.symm y) := by
    rw [← neighborSet_eq_iff_of_iso e, e.apply_symm_apply, e.apply_symm_apply]; exact hxy
  exact e.symm.injective (hG h')

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasTwins`. -/
theorem Iso.hasTwins_iff (e : G ≃g H) : G.HasTwins ↔ H.HasTwins := by
  rw [hasTwins_iff_not_isTwinFree, hasTwins_iff_not_isTwinFree, e.isTwinFree_iff]

/-- Every complete graph is twin-free. -/
theorem isTwinFree_completeGraph (V : Type*) : (completeGraph V).IsTwinFree := fun _ _ huv ↦
  by_contra fun hne ↦ not_adj_of_neighborSet_eq huv hne

end Twins

/-! ### 2. Canonical Involution and Canonical Automorphism Subgroup -/

section CanonicalAut

variable {V W : Type*}

/-- The canonical fixed-point-free involution `τ` of `G.bipartiteDoubleCover` exchanging
`Sum.inl v` and `Sum.inr v`. -/
def bipartiteDoubleCoverSwap (G : SimpleGraph V) :
    G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover where
  toEquiv := Equiv.sumComm V V
  map_rel_iff' := by rintro (u | u) (v | v) <;> simp

@[simp]
theorem bipartiteDoubleCoverSwap_inl (G : SimpleGraph V) (v : V) :
    G.bipartiteDoubleCoverSwap (.inl v) = .inr v := rfl

@[simp]
theorem bipartiteDoubleCoverSwap_inr (G : SimpleGraph V) (v : V) :
    G.bipartiteDoubleCoverSwap (.inr v) = .inl v := rfl

@[simp]
theorem bipartiteDoubleCoverSwap_symm (G : SimpleGraph V) :
    G.bipartiteDoubleCoverSwap.symm = G.bipartiteDoubleCoverSwap := by ext (v | v) <;> rfl

@[simp]
theorem bipartiteDoubleCoverSwap_inv (G : SimpleGraph V) :
    G.bipartiteDoubleCoverSwap⁻¹ = G.bipartiteDoubleCoverSwap := bipartiteDoubleCoverSwap_symm G

@[simp]
theorem bipartiteDoubleCoverSwap_mul_self (G : SimpleGraph V) :
    G.bipartiteDoubleCoverSwap * G.bipartiteDoubleCoverSwap = 1 := by ext (v | v) <;> rfl

@[simp]
theorem bipartiteDoubleCoverSwap_sq (G : SimpleGraph V) :
    G.bipartiteDoubleCoverSwap ^ 2 = 1 := by rw [sq, bipartiteDoubleCoverSwap_mul_self]

/-- On any nonempty vertex type, the canonical involution `τ` is nontrivial. -/
theorem bipartiteDoubleCoverSwap_ne_one [Nonempty V] (G : SimpleGraph V) :
    G.bipartiteDoubleCoverSwap ≠ 1 := fun h ↦ by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := DFunLike.congr_fun h (.inl v)
  simp only [bipartiteDoubleCoverSwap_inl, RelIso.coe_one, id_eq] at hv
  exact Sum.inr_ne_inl hv

/-- On any nonempty vertex type, the canonical involution `τ` has order `2`. -/
theorem orderOf_bipartiteDoubleCoverSwap [Nonempty V] (G : SimpleGraph V) :
    orderOf G.bipartiteDoubleCoverSwap = 2 := by
  rw [orderOf_eq_iff (by decide : 0 < 2)]
  refine ⟨G.bipartiteDoubleCoverSwap_sq, fun m hm hpos ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  rw [pow_one]; exact G.bipartiteDoubleCoverSwap_ne_one

/-- The canonical group homomorphism embedding `Aut(G)` into `Aut(G.bipartiteDoubleCover)`. -/
def autToBipartiteDoubleCover (G : SimpleGraph V) :
    (G ≃g G) →* (G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover) where
  toFun := Iso.bipartiteDoubleCover
  map_one' := by ext (v | v) <;> rfl
  map_mul' _ _ := by ext (v | v) <;> rfl

/-- Evaluation of `SimpleGraph.autToBipartiteDoubleCover` agrees with `Iso.bipartiteDoubleCover`. -/
theorem autToBipartiteDoubleCover_apply (G : SimpleGraph V) (ψ : G ≃g G) :
    G.autToBipartiteDoubleCover ψ = ψ.bipartiteDoubleCover := rfl

/-- Action of `SimpleGraph.autToBipartiteDoubleCover` on the left copy `Sum.inl v`. -/
theorem autToBipartiteDoubleCover_inl (G : SimpleGraph V) (ψ : G ≃g G) (v : V) :
    G.autToBipartiteDoubleCover ψ (.inl v) = .inl (ψ v) := rfl

/-- Action of `SimpleGraph.autToBipartiteDoubleCover` on the right copy `Sum.inr v`. -/
theorem autToBipartiteDoubleCover_inr (G : SimpleGraph V) (ψ : G ≃g G) (v : V) :
    G.autToBipartiteDoubleCover ψ (.inr v) = .inr (ψ v) := rfl

/-- The canonical embedding `Aut(G) →* Aut(G.bipartiteDoubleCover)` is injective. -/
theorem injective_autToBipartiteDoubleCover (G : SimpleGraph V) :
    Function.Injective G.autToBipartiteDoubleCover := fun _ _ h ↦
  RelIso.ext fun v ↦ Sum.inl.inj (DFunLike.congr_fun h (.inl v))

/-- Every lifted automorphism of `G` commutes with the canonical involution `τ`. -/
theorem commute_autToBipartiteDoubleCover_swap (G : SimpleGraph V) (ψ : G ≃g G) :
    Commute (G.autToBipartiteDoubleCover ψ) G.bipartiteDoubleCoverSwap := by ext (v | v) <;> rfl

/-- The canonical automorphism subgroup `Aut(G) × ⟨τ⟩ ≤ Aut(G.bipartiteDoubleCover)`. -/
def canonicalDoubleCoverAut (G : SimpleGraph V) :
    Subgroup (G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover) :=
  G.autToBipartiteDoubleCover.range ⊔ Subgroup.zpowers G.bipartiteDoubleCoverSwap

/-- Membership in the cyclic subgroup generated by the canonical involution `τ`. -/
theorem mem_zpowers_bipartiteDoubleCoverSwap_iff (G : SimpleGraph V)
    (x : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover) :
    x ∈ Subgroup.zpowers G.bipartiteDoubleCoverSwap ↔
      x = 1 ∨ x = G.bipartiteDoubleCoverSwap := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (· ▸ one_mem _) (· ▸ Subgroup.mem_zpowers _)⟩
  subst hk
  have hsq : G.bipartiteDoubleCoverSwap ^ (2 : ℤ) = 1 := by
    exact_mod_cast G.bipartiteDoubleCoverSwap_sq
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; change G.bipartiteDoubleCoverSwap ^ (m + m) = 1
    rw [← two_mul, zpow_mul, hsq, one_zpow]
  · right; change G.bipartiteDoubleCoverSwap ^ (2 * m + 1) = G.bipartiteDoubleCoverSwap
    rw [zpow_add, zpow_one, zpow_mul, hsq, one_zpow, one_mul]

/-- An automorphism of `G.bipartiteDoubleCover` lies in `G.canonicalDoubleCoverAut` if and only
if it is `autToBipartiteDoubleCover ψ` or `τ * autToBipartiteDoubleCover ψ` for some `ψ : G ≃g G`.
-/
theorem mem_canonicalDoubleCoverAut_iff (G : SimpleGraph V)
    (φ : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover) :
    φ ∈ G.canonicalDoubleCoverAut ↔
      ∃ ψ : G ≃g G, φ = G.autToBipartiteDoubleCover ψ ∨
        φ = G.bipartiteDoubleCoverSwap * G.autToBipartiteDoubleCover ψ := by
  let K : Subgroup (G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover) :=
    { carrier := {x | ∃ ψ : G ≃g G, x = G.autToBipartiteDoubleCover ψ ∨
        x = G.bipartiteDoubleCoverSwap * G.autToBipartiteDoubleCover ψ}
      one_mem' := ⟨1, Or.inl (map_one _).symm⟩
      mul_mem' := by
        rintro x y ⟨ψ₁, hx⟩ ⟨ψ₂, hy⟩
        refine ⟨ψ₁ * ψ₂, ?_⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Or.inl (map_mul _ _ _).symm
        · exact Or.inr (by
            rw [← mul_assoc, (G.commute_autToBipartiteDoubleCover_swap ψ₁).eq, mul_assoc, map_mul])
        · exact Or.inr (by rw [mul_assoc, map_mul])
        · exact Or.inl (by
            rw [mul_assoc, ← mul_assoc (G.autToBipartiteDoubleCover ψ₁),
              (G.commute_autToBipartiteDoubleCover_swap ψ₁).eq, ← mul_assoc, ← mul_assoc,
              G.bipartiteDoubleCoverSwap_mul_self, one_mul, map_mul])
      inv_mem' := by
        rintro x ⟨ψ, rfl | rfl⟩
        · exact ⟨ψ⁻¹, Or.inl (map_inv _ _).symm⟩
        · exact ⟨ψ⁻¹, Or.inr (by
            rw [mul_inv_rev, G.bipartiteDoubleCoverSwap_inv, ← map_inv,
              (G.commute_autToBipartiteDoubleCover_swap ψ⁻¹).eq])⟩ }
  have hle : G.canonicalDoubleCoverAut ≤ K := sup_le (by rintro _ ⟨ψ, rfl⟩; exact ⟨ψ, Or.inl rfl⟩)
    fun x hx ↦ by
      rcases (G.mem_zpowers_bipartiteDoubleCoverSwap_iff x).mp hx with rfl | rfl
      · exact ⟨1, Or.inl (map_one _).symm⟩
      · exact ⟨1, Or.inr (by rw [map_one, mul_one])⟩
  refine ⟨fun hφ ↦ hle hφ, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  rcases hψ with rfl | rfl
  · exact Subgroup.mem_sup_left ⟨ψ, rfl⟩
  · exact mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) (Subgroup.mem_sup_left ⟨ψ, rfl⟩)

/-- For any nonempty graph `G`, `G.canonicalDoubleCoverAut` is canonically isomorphic to the
direct product `(G ≃g G) × Subgroup.zpowers G.bipartiteDoubleCoverSwap`. -/
noncomputable def canonicalDoubleCoverAutMulEquiv [Nonempty V] (G : SimpleGraph V) :
    G.canonicalDoubleCoverAut ≃*
      (G ≃g G) × Subgroup.zpowers G.bipartiteDoubleCoverSwap := by
  let f : (G ≃g G) × Subgroup.zpowers G.bipartiteDoubleCoverSwap →* G.canonicalDoubleCoverAut :=
    { toFun := fun p ↦ ⟨G.autToBipartiteDoubleCover p.1 * p.2.val,
        mul_mem (Subgroup.mem_sup_left ⟨p.1, rfl⟩) (Subgroup.mem_sup_right p.2.property)⟩
      map_one' := by ext (v | v) <;> rfl
      map_mul' := fun p q ↦ Subtype.ext <| by
        change G.autToBipartiteDoubleCover (p.1 * q.1) * (p.2.val * q.2.val) =
          (G.autToBipartiteDoubleCover p.1 * p.2.val) * (G.autToBipartiteDoubleCover q.1 * q.2.val)
        have hcomm : Commute p.2.val (G.autToBipartiteDoubleCover q.1) := by
          rcases (G.mem_zpowers_bipartiteDoubleCoverSwap_iff p.2.val).mp p.2.property with h | h
              <;> rw [h]
          · exact Commute.one_left _
          · exact (G.commute_autToBipartiteDoubleCover_swap q.1).symm
        rw [map_mul, mul_assoc, ← mul_assoc (G.autToBipartiteDoubleCover q.1), ← hcomm.eq,
          mul_assoc, ← mul_assoc (G.autToBipartiteDoubleCover p.1)] }
  refine (MulEquiv.ofBijective f ⟨fun p q hpq ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩).symm
  · have hval : G.autToBipartiteDoubleCover p.1 * p.2.val =
        G.autToBipartiteDoubleCover q.1 * q.2.val := congrArg Subtype.val hpq
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h2 : p.2 = q.2 := Subtype.ext <| by
      rcases (G.mem_zpowers_bipartiteDoubleCoverSwap_iff p.2.val).mp p.2.property with hp | hp <;>
        rcases (G.mem_zpowers_bipartiteDoubleCoverSwap_iff q.2.val).mp q.2.property with hq | hq
      · rw [hp, hq]
      · exfalso; have hv := DFunLike.congr_fun hval (.inl v₀); rw [hp, hq] at hv
        exact Sum.inl_ne_inr hv
      · exfalso; have hv := DFunLike.congr_fun hval (.inl v₀); rw [hp, hq] at hv
        exact Sum.inr_ne_inl hv
      · rw [hp, hq]
    exact Prod.ext (G.injective_autToBipartiteDoubleCover (mul_right_cancel (h2 ▸ hval))) h2
  · obtain ⟨ψ, rfl | rfl⟩ := (G.mem_canonicalDoubleCoverAut_iff φ).mp hφ
    · exact ⟨(ψ, 1), Subtype.ext (mul_one _)⟩
    · exact ⟨(ψ, ⟨G.bipartiteDoubleCoverSwap, Subgroup.mem_zpowers _⟩),
        Subtype.ext (G.commute_autToBipartiteDoubleCover_swap ψ).eq⟩

/-- A simple graph `G` is *stable* if every automorphism of `G.bipartiteDoubleCover` lies in the
canonical automorphism subgroup `G.canonicalDoubleCoverAut`. -/
def IsStable (G : SimpleGraph V) : Prop :=
  G.canonicalDoubleCoverAut = ⊤

/-- Definitional unfolding of `SimpleGraph.IsStable`. -/
lemma isStable_def (G : SimpleGraph V) :
    G.IsStable = (G.canonicalDoubleCoverAut = ⊤) := rfl

/-- A simple graph `G` is stable if and only if every automorphism of `G.bipartiteDoubleCover`
belongs to `G.canonicalDoubleCoverAut`. -/
@[grind =]
theorem isStable_iff {G : SimpleGraph V} :
    G.IsStable ↔ ∀ φ : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover,
      φ ∈ G.canonicalDoubleCoverAut := by
  rw [isStable_def, Subgroup.eq_top_iff']

/-- If the canonical involution generates the whole automorphism group of `G.bipartiteDoubleCover`,
then `G` is stable. -/
theorem isStable_of_zpowers_swap_eq_top {G : SimpleGraph V}
    (h : Subgroup.zpowers G.bipartiteDoubleCoverSwap = ⊤) : G.IsStable := by
  rw [isStable_def, canonicalDoubleCoverAut, h, sup_top_eq]

private lemma isStable_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsStable) : H.IsStable := by
  rw [isStable_iff] at hG ⊢
  intro φ
  let φ' := (e.bipartiteDoubleCover.trans φ).trans e.bipartiteDoubleCover.symm
  have hconj : ∀ x : V ⊕ V, e.bipartiteDoubleCover (φ' x) = φ (e.bipartiteDoubleCover x) :=
    fun _ ↦ e.bipartiteDoubleCover.apply_symm_apply _
  obtain ⟨ψ, hψ | hψ⟩ := (G.mem_canonicalDoubleCoverAut_iff φ').mp (hG φ') <;>
    rw [H.mem_canonicalDoubleCoverAut_iff]
  · refine ⟨(e.symm.trans ψ).trans e, Or.inl ?_⟩
    ext (w | w)
    · have hw := congrArg e.bipartiteDoubleCover (DFunLike.congr_fun hψ (.inl (e.symm w)))
      rwa [hconj, Iso.bipartiteDoubleCover_inl, e.apply_symm_apply] at hw
    · have hw := congrArg e.bipartiteDoubleCover (DFunLike.congr_fun hψ (.inr (e.symm w)))
      rwa [hconj, Iso.bipartiteDoubleCover_inr, e.apply_symm_apply] at hw
  · refine ⟨(e.symm.trans ψ).trans e, Or.inr ?_⟩
    ext (w | w)
    · have hw := congrArg e.bipartiteDoubleCover (DFunLike.congr_fun hψ (.inl (e.symm w)))
      rwa [hconj, Iso.bipartiteDoubleCover_inl, e.apply_symm_apply] at hw
    · have hw := congrArg e.bipartiteDoubleCover (DFunLike.congr_fun hψ (.inr (e.symm w)))
      rwa [hconj, Iso.bipartiteDoubleCover_inr, e.apply_symm_apply] at hw

/-- Graph isomorphisms preserve and reflect stability. -/
theorem Iso.isStable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsStable ↔ H.IsStable :=
  ⟨isStable_of_iso e, isStable_of_iso e.symm⟩

end CanonicalAut

/-! ### 3. Bipartition-Preserving Pair Automorphisms and Basic Instability -/

section PairAut

variable {V : Type*} {G : SimpleGraph V}

/-- A pair `(g₁, g₂)` of vertex permutations defines a bipartition-preserving automorphism of
`G.bipartiteDoubleCover` if `G.Adj (g₁ u) (g₂ v) ↔ G.Adj u v` for all `u, v : V`. -/
def IsDoubleCoverPairAut (G : SimpleGraph V) (g₁ g₂ : Equiv.Perm V) : Prop :=
  ∀ u v : V, G.Adj (g₁ u) (g₂ v) ↔ G.Adj u v

/-- Definitional unfolding of `SimpleGraph.IsDoubleCoverPairAut`. -/
lemma isDoubleCoverPairAut_def (G : SimpleGraph V) (g₁ g₂ : Equiv.Perm V) :
    G.IsDoubleCoverPairAut g₁ g₂ = ∀ u v : V, G.Adj (g₁ u) (g₂ v) ↔ G.Adj u v := rfl

/-- Characterization of `SimpleGraph.IsDoubleCoverPairAut`. -/
@[grind =]
theorem isDoubleCoverPairAut_iff {g₁ g₂ : Equiv.Perm V} :
    G.IsDoubleCoverPairAut g₁ g₂ ↔ ∀ u v : V, G.Adj (g₁ u) (g₂ v) ↔ G.Adj u v := .rfl

/-- The identity pair `(1, 1)` is a double-cover pair automorphism. -/
theorem isDoubleCoverPairAut_refl (G : SimpleGraph V) :
    G.IsDoubleCoverPairAut 1 1 := fun _ _ ↦ Iff.rfl

/-- Symmetry of `IsDoubleCoverPairAut`: if `(g₁, g₂)` is a pair automorphism, so is `(g₂, g₁)`. -/
theorem IsDoubleCoverPairAut.symm {g₁ g₂ : Equiv.Perm V} (h : G.IsDoubleCoverPairAut g₁ g₂) :
    G.IsDoubleCoverPairAut g₂ g₁ := fun u v ↦ by rw [G.adj_comm, h v u, G.adj_comm]

/-- Inversion of `IsDoubleCoverPairAut`: if `(g₁, g₂)` is a pair automorphism, so is
`(g₁⁻¹, g₂⁻¹)`. -/
theorem IsDoubleCoverPairAut.inv {g₁ g₂ : Equiv.Perm V} (h : G.IsDoubleCoverPairAut g₁ g₂) :
    G.IsDoubleCoverPairAut g₁⁻¹ g₂⁻¹ := fun u v ↦ by simpa using (h (g₁⁻¹ u) (g₂⁻¹ v)).symm

/-- Composition of pair automorphisms: `(g₁, g₂)` and `(h₁, h₂)` compose to
`(g₁ * h₁, g₂ * h₂)`. -/
theorem IsDoubleCoverPairAut.mul {g₁ g₂ h₁ h₂ : Equiv.Perm V}
    (hg : G.IsDoubleCoverPairAut g₁ g₂) (hh : G.IsDoubleCoverPairAut h₁ h₂) :
    G.IsDoubleCoverPairAut (g₁ * h₁) (g₂ * h₂) := fun u v ↦ (hg (h₁ u) (h₂ v)).trans (hh u v)

/-- Natural-number powers of a pair automorphism are pair automorphisms. -/
theorem IsDoubleCoverPairAut.pow {g₁ g₂ : Equiv.Perm V} (h : G.IsDoubleCoverPairAut g₁ g₂)
    (n : ℕ) : G.IsDoubleCoverPairAut (g₁ ^ n) (g₂ ^ n) := by
  induction n with
  | zero => simpa using G.isDoubleCoverPairAut_refl
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- A diagonal pair `(g, g)` is a double-cover pair automorphism if and only if `g` underlies an
automorphism of `G`. -/
theorem isDoubleCoverPairAut_self_iff_exists_iso (G : SimpleGraph V) (g : Equiv.Perm V) :
    G.IsDoubleCoverPairAut g g ↔ ∃ ψ : G ≃g G, ψ.toEquiv = g :=
  ⟨fun h ↦ ⟨⟨g, fun {_ _} ↦ h _ _⟩, rfl⟩, fun ⟨ψ, hψ⟩ _ _ ↦ hψ ▸ ψ.map_rel_iff⟩

/-- Every automorphism of `G` yields a diagonal double-cover pair automorphism. -/
theorem isDoubleCoverPairAut_of_iso (ψ : G ≃g G) :
    G.IsDoubleCoverPairAut ψ.toEquiv ψ.toEquiv := fun _ _ ↦ ψ.map_rel_iff

/-- The automorphism of `G.bipartiteDoubleCover` determined by a pair automorphism `(g₁, g₂)`. -/
def doubleCoverPairAut (G : SimpleGraph V) {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) :
    G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover where
  toEquiv := Equiv.sumCongr g₁ g₂
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> [simp; simpa using h u v; simpa using h.symm u v; simp]

@[simp]
theorem doubleCoverPairAut_inl {g₁ g₂ : Equiv.Perm V} (h : G.IsDoubleCoverPairAut g₁ g₂) (v : V) :
    G.doubleCoverPairAut h (.inl v) = .inl (g₁ v) := rfl

@[simp]
theorem doubleCoverPairAut_inr {g₁ g₂ : Equiv.Perm V} (h : G.IsDoubleCoverPairAut g₁ g₂) (v : V) :
    G.doubleCoverPairAut h (.inr v) = .inr (g₂ v) := rfl

@[simp]
theorem doubleCoverPairAut_symm {g₁ g₂ : Equiv.Perm V} (h : G.IsDoubleCoverPairAut g₁ g₂) :
    (G.doubleCoverPairAut h).symm = G.doubleCoverPairAut h.inv := by ext (v | v) <;> rfl

@[simp]
theorem doubleCoverPairAut_mul {g₁ g₂ h₁ h₂ : Equiv.Perm V}
    (hg : G.IsDoubleCoverPairAut g₁ g₂) (hh : G.IsDoubleCoverPairAut h₁ h₂) :
    G.doubleCoverPairAut hg * G.doubleCoverPairAut hh = G.doubleCoverPairAut (hg.mul hh) := by
  ext (v | v) <;> rfl

/-- Conjugating `(g₁, g₂)` by the canonical involution `τ` yields `(g₂, g₁)`. -/
@[simp]
theorem swap_mul_doubleCoverPairAut_mul_swap {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) :
    G.bipartiteDoubleCoverSwap * G.doubleCoverPairAut h * G.bipartiteDoubleCoverSwap =
      G.doubleCoverPairAut h.symm := by ext (v | v) <;> rfl

/-- On a nonempty vertex type, a pair automorphism `(g₁, g₂)` belongs to
`G.canonicalDoubleCoverAut` if and only if `g₁ = g₂`. -/
theorem mem_canonicalDoubleCoverAut_doubleCoverPairAut_iff [Nonempty V] {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) :
    G.doubleCoverPairAut h ∈ G.canonicalDoubleCoverAut ↔ g₁ = g₂ := by
  rw [G.mem_canonicalDoubleCoverAut_iff]
  constructor
  · rintro ⟨ψ, hψ | hψ⟩
    · exact Equiv.ext fun v ↦ (Sum.inl.inj (DFunLike.congr_fun hψ (.inl v))).trans
        (Sum.inr.inj (DFunLike.congr_fun hψ (.inr v))).symm
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      exact (Sum.inl_ne_inr (DFunLike.congr_fun hψ (.inl v₀))).elim
  · rintro rfl
    obtain ⟨ψ, hψ⟩ := (G.isDoubleCoverPairAut_self_iff_exists_iso g₁).mp h
    refine ⟨ψ, Or.inl ?_⟩
    ext (v | v)
    · exact congrArg Sum.inl (by rw [← hψ])
    · exact congrArg Sum.inr (by rw [← hψ])

/-- Every graph with twins is unstable. -/
theorem not_isStable_of_hasTwins (h : G.HasTwins) : ¬ G.IsStable := by
  classical
  obtain ⟨u, v, huv, hN⟩ := h
  have : Nonempty V := ⟨u⟩
  have hpair : G.IsDoubleCoverPairAut (Equiv.swap u v) 1 := fun a b ↦ by
    have hN_iff : ∀ w : V, G.Adj u w ↔ G.Adj v w := fun w ↦ by
      simpa [mem_neighborSet] using Set.ext_iff.mp hN w
    by_cases ha : a = u
    · subst ha; simp [hN_iff]
    · by_cases hav : a = v
      · subst hav; simp [hN_iff]
      · simp [Equiv.swap_apply_of_ne_of_ne ha hav]
  intro hstab
  have heq := (mem_canonicalDoubleCoverAut_doubleCoverPairAut_iff hpair).mp
    ((isStable_iff.mp hstab) _)
  have hu : v = u := by simpa using congrArg (fun σ : Equiv.Perm V ↦ σ u) heq
  exact huv hu.symm

/-- Every graph that is not preconnected is unstable. -/
theorem not_isStable_of_not_preconnected (h : ¬ G.Preconnected) : ¬ G.IsStable := by
  classical
  rw [Preconnected] at h; push Not at h
  obtain ⟨u₀, v₀, hnr⟩ := h
  let C : Set V := {x | G.Reachable u₀ x}
  let φFun : V ⊕ V → V ⊕ V
    | .inl x => if x ∈ C then .inr x else .inl x
    | .inr x => if x ∈ C then .inl x else .inr x
  have hinv : Function.LeftInverse φFun φFun := fun s ↦ by
    rcases s with x | x <;> by_cases hx : x ∈ C <;> simp [φFun, hx]
  have hC_adj : ∀ {x y : V}, G.Adj x y → (x ∈ C ↔ y ∈ C) := fun hadj ↦
    ⟨fun hx ↦ hx.trans hadj.reachable, fun hy ↦ hy.trans hadj.symm.reachable⟩
  let φ : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover :=
    { toEquiv := ⟨φFun, φFun, hinv, hinv⟩
      map_rel_iff' := by
        rintro (x | x) (y | y) <;> by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;>
          simp only [Equiv.coe_fn_mk, φFun, hx, hy, ↓reduceIte]
        all_goals first
          | rfl
          | exact ⟨fun hadj ↦ hy ((hC_adj hadj).mp hx), False.elim⟩
          | exact ⟨fun hadj ↦ hx ((hC_adj hadj).mpr hy), False.elim⟩
          | exact ⟨False.elim, fun hadj ↦ hy ((hC_adj hadj).mp hx)⟩
          | exact ⟨False.elim, fun hadj ↦ hx ((hC_adj hadj).mpr hy)⟩ }
  intro hstab
  obtain ⟨ψ, hψ | hψ⟩ := (G.mem_canonicalDoubleCoverAut_iff φ).mp ((isStable_iff.mp hstab) φ)
  · have hu : φ (.inl u₀) = .inr u₀ := ite_eq_left (Reachable.refl u₀)
    rw [hψ] at hu; exact Sum.inl_ne_inr hu
  · have hv : φ (.inl v₀) = .inl v₀ := ite_eq_right hnr
    rw [hψ] at hv; exact Sum.inr_ne_inl hv

/-- On a nonempty vertex type, every disconnected graph is unstable. -/
theorem not_isStable_of_not_connected [Nonempty V] (h : ¬ G.Connected) : ¬ G.IsStable :=
  not_isStable_of_not_preconnected fun hp ↦ h ⟨hp⟩

end PairAut

/-! ### 4. Weichsel's Theorem and Connected Nonbipartite Characterization -/

section Weichsel

variable {V : Type*} {G : SimpleGraph V}

private lemma reachable_liftWalk {u v : V} (p : G.Walk u v) (b : Bool) :
    G.bipartiteDoubleCover.Reachable (if b then .inr u else .inl u)
      (if (b != (p.length % 2 == 1)) then .inr v else .inl v) := by
  induction p generalizing b with
  | nil => simp
  | @cons a c d hadj q ih =>
    have hstep : G.bipartiteDoubleCover.Adj (if b then .inr a else .inl a)
        (if !b then .inr c else .inl c) := by cases b <;> simpa using hadj
    have hlen : (b != ((Walk.cons hadj q).length % 2 == 1)) = ((!b) != (q.length % 2 == 1)) := by
      rw [Walk.length_cons, Nat.add_mod]
      rcases Nat.mod_two_eq_zero_or_one q.length with hq | hq <;> rw [hq] <;> cases b <;> rfl
    exact hlen ▸ hstep.reachable.trans (ih (!b))

private lemma walk_parity_bipartiteDoubleCover {x y : V ⊕ V}
    (p : G.bipartiteDoubleCover.Walk x y) :
    (x.isLeft = y.isLeft ↔ Even p.length) ∧
      ∃ r : G.Walk (Sum.elim id id x) (Sum.elim id id y), r.length = p.length := by
  induction p with
  | nil => exact ⟨by simp, ⟨Walk.nil, rfl⟩⟩
  | @cons a b c hadj q ih =>
    have hstep : a.isLeft ≠ b.isLeft ∧ G.Adj (Sum.elim id id a) (Sum.elim id id b) := by
      rcases a with u | u <;> rcases b with v | v <;> simp_all
    obtain ⟨r, hr⟩ := ih.2
    refine ⟨?_, ⟨Walk.cons hstep.2 r, by rw [Walk.length_cons, Walk.length_cons, hr]⟩⟩
    rw [Walk.length_cons, Nat.even_add_one, ← ih.1]
    cases ha : a.isLeft <;> cases hb : b.isLeft <;> cases hc : c.isLeft <;> simp_all

/-- **Weichsel's theorem for bipartite double covers**: `G.bipartiteDoubleCover` is connected if
and only if `G` is connected and nonbipartite. -/
theorem connected_bipartiteDoubleCover_iff (G : SimpleGraph V) :
    G.bipartiteDoubleCover.Connected ↔ G.Connected ∧ ¬ G.IsBipartite := by
  constructor
  · intro hconn
    have : Nonempty V := by obtain ⟨x⟩ := hconn.nonempty; exact ⟨Sum.elim id id x⟩
    refine ⟨⟨fun u v ↦ (hconn.preconnected (.inl u) (.inl v)).elim fun p ↦
        (walk_parity_bipartiteDoubleCover p).2.elim fun r _ ↦ r.reachable⟩, fun ⟨c⟩ ↦ ?_⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨p⟩ := hconn.preconnected (.inl v₀) (.inr v₀)
    have hodd : Odd p.length := by
      rw [← Nat.not_even_iff_odd, ← (walk_parity_bipartiteDoubleCover p).1]; simp
    obtain ⟨r, hr⟩ := (walk_parity_bipartiteDoubleCover p).2
    simpa using ((G.recolorOfEquiv finTwoEquiv c).odd_length_iff_not_congr r).mp (hr ▸ hodd)
  · rintro ⟨hconn, hnb⟩
    have : Nonempty V := hconn.nonempty
    obtain ⟨v₀⟩ := hconn.nonempty
    have hflip : G.bipartiteDoubleCover.Reachable (.inl v₀) (.inr v₀) := by
      by_contra hnr; apply hnb; classical
      let f : V → Bool := fun v ↦ decide (G.bipartiteDoubleCover.Reachable (.inl v₀) (.inl v))
      refine ⟨G.recolorOfEquiv finTwoEquiv.symm (Coloring.mk f fun {u w} hadj heq ↦ ?_)⟩
      by_cases hu : G.bipartiteDoubleCover.Reachable (.inl v₀) (.inl u)
      · have hw : G.bipartiteDoubleCover.Reachable (.inl v₀) (.inl w) :=
          of_decide_eq_true (heq.symm.trans (decide_eq_true hu))
        exact hnr ((hu.trans (Adj.reachable (show G.bipartiteDoubleCover.Adj (.inl u) (.inr w)
          from hadj))).trans (hw.symm.map G.bipartiteDoubleCoverSwap.toHom))
      · have hw : ¬ G.bipartiteDoubleCover.Reachable (.inl v₀) (.inl w) := fun hw' ↦
          hu (of_decide_eq_true (heq.trans (decide_eq_true hw')))
        obtain ⟨p⟩ := hconn.preconnected v₀ u
        have hp := reachable_liftWalk p false
        rcases Nat.mod_two_eq_zero_or_one p.length with h0 | h1
        · exact hu (by rw [h0] at hp; simpa using hp)
        · exact hw ((by rw [h1] at hp; simpa using hp :
            G.bipartiteDoubleCover.Reachable (.inl v₀) (.inr u)).trans
              (Adj.reachable (show G.bipartiteDoubleCover.Adj (.inr u) (.inl w) from hadj)))
    have hreach : ∀ z : V ⊕ V, G.bipartiteDoubleCover.Reachable (.inl v₀) z := fun z ↦ by
      obtain ⟨p⟩ := hconn.preconnected v₀ (Sum.elim id id z)
      have hp := reachable_liftWalk p false; have hp' := reachable_liftWalk p true
      rcases z with w | w <;> rcases Nat.mod_two_eq_zero_or_one p.length with h0 | h1
      · rw [h0] at hp; simpa using hp
      · rw [h1] at hp'; exact hflip.trans (by simpa using hp')
      · rw [h0] at hp'; exact hflip.trans (by simpa using hp')
      · rw [h1] at hp; simpa using hp
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

private lemma pairAut_of_preserves_isRight
    (ψ : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover)
    (hpres : ∀ x : V ⊕ V, (ψ x).isRight = x.isRight) :
    ∃ (g₁ g₂ : Equiv.Perm V) (h : G.IsDoubleCoverPairAut g₁ g₂),
      ψ = G.doubleCoverPairAut h := by
  have hsymm : ∀ x : V ⊕ V, (ψ.symm x).isRight = x.isRight := fun x ↦ by
    have h := hpres (ψ.symm x); rw [ψ.apply_symm_apply] at h; exact h.symm
  have hinl : ∀ v : V, (ψ (.inl v)).isLeft := fun v ↦ by
    have h := hpres (.inl v); cases hx : ψ (.inl v) <;> rw [hx] at h <;> simp at h ⊢
  have hinl' : ∀ v : V, (ψ.symm (.inl v)).isLeft := fun v ↦ by
    have h := hsymm (.inl v); cases hx : ψ.symm (.inl v) <;> rw [hx] at h <;> simp at h ⊢
  have hinr : ∀ v : V, (ψ (.inr v)).isRight := fun v ↦ hpres (.inr v)
  have hinr' : ∀ v : V, (ψ.symm (.inr v)).isRight := fun v ↦ hsymm (.inr v)
  let g₁ : Equiv.Perm V :=
    ⟨fun v ↦ (ψ (.inl v)).getLeft (hinl v), fun v ↦ (ψ.symm (.inl v)).getLeft (hinl' v),
      fun v ↦ Sum.inl.inj (by rw [Sum.inl_getLeft, Sum.inl_getLeft, ψ.symm_apply_apply]),
      fun v ↦ Sum.inl.inj (by rw [Sum.inl_getLeft, Sum.inl_getLeft, ψ.apply_symm_apply])⟩
  let g₂ : Equiv.Perm V :=
    ⟨fun v ↦ (ψ (.inr v)).getRight (hinr v), fun v ↦ (ψ.symm (.inr v)).getRight (hinr' v),
      fun v ↦ Sum.inr.inj (by rw [Sum.inr_getRight, Sum.inr_getRight, ψ.symm_apply_apply]),
      fun v ↦ Sum.inr.inj (by rw [Sum.inr_getRight, Sum.inr_getRight, ψ.apply_symm_apply])⟩
  have h1 : ∀ v : V, ψ (.inl v) = .inl (g₁ v) := fun v ↦ (Sum.inl_getLeft _ (hinl v)).symm
  have h2 : ∀ v : V, ψ (.inr v) = .inr (g₂ v) := fun v ↦ (Sum.inr_getRight _ (hinr v)).symm
  refine ⟨g₁, g₂, fun u v ↦ ?_, by ext (v | v) <;> [exact h1 v; exact h2 v]⟩
  have hadj := ψ.map_rel_iff (a := .inl u) (b := .inr v)
  rwa [h1, h2] at hadj

/-- Every automorphism of a connected bipartite double cover either preserves the canonical
bipartition (and is a pair automorphism `(g₁, g₂)`) or swaps it (and is `τ * (g₁, g₂)`). -/
theorem bipartiteDoubleCover_aut_decomp (hconn : G.Connected) (hnb : ¬ G.IsBipartite)
    (φ : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover) :
    ∃ (g₁ g₂ : Equiv.Perm V) (h : G.IsDoubleCoverPairAut g₁ g₂),
      φ = G.doubleCoverPairAut h ∨ φ = G.bipartiteDoubleCoverSwap * G.doubleCoverPairAut h := by
  have hdc : G.bipartiteDoubleCover.Connected :=
    (G.connected_bipartiteDoubleCover_iff).mpr ⟨hconn, hnb⟩
  let c : G.bipartiteDoubleCover.Coloring Bool :=
    Coloring.mk Sum.isRight <| by rintro (u | u) (v | v) hadj <;> simp_all
  rcases Coloring.eq_or_eq_recolorOfEquiv_boolNot hdc.preconnected c (c.comp φ.toHom) with
    heq | hswap
  · obtain ⟨g₁, g₂, h, rfl⟩ := pairAut_of_preserves_isRight φ (fun x ↦ DFunLike.congr_fun heq x)
    exact ⟨g₁, g₂, h, Or.inl rfl⟩
  · have hpres : ∀ x : V ⊕ V, ((G.bipartiteDoubleCoverSwap * φ) x).isRight = x.isRight := fun x ↦ by
      have hx : (φ x).isRight = !(x.isRight) := DFunLike.congr_fun hswap x
      change (G.bipartiteDoubleCoverSwap (φ x)).isRight = x.isRight
      cases hfx : φ x <;> rw [hfx] at hx
      · simp only [bipartiteDoubleCoverSwap_inl, Sum.isRight_inr]; cases x <;> simp_all
      · simp only [bipartiteDoubleCoverSwap_inr, Sum.isRight_inl]; cases x <;> simp_all
    obtain ⟨g₁, g₂, h, hψ⟩ := pairAut_of_preserves_isRight (G.bipartiteDoubleCoverSwap * φ) hpres
    refine ⟨g₁, g₂, h, Or.inr ?_⟩
    have hmul := congrArg (G.bipartiteDoubleCoverSwap * ·) hψ
    rwa [← mul_assoc, G.bipartiteDoubleCoverSwap_mul_self, one_mul] at hmul

/-- A connected nonbipartite graph `G` is unstable if and only if there exist distinct vertex
permutations `g₁ ≠ g₂` forming a double-cover pair automorphism of `G`. -/
theorem not_isStable_iff_exists_pairAut (hconn : G.Connected) (hnb : ¬ G.IsBipartite) :
    ¬ G.IsStable ↔ ∃ g₁ g₂ : Equiv.Perm V, g₁ ≠ g₂ ∧ G.IsDoubleCoverPairAut g₁ g₂ := by
  have : Nonempty V := hconn.nonempty
  constructor
  · intro hns
    rw [isStable_iff] at hns; push Not at hns
    obtain ⟨φ, hφ⟩ := hns
    obtain ⟨g₁, g₂, hpair, rfl | rfl⟩ := G.bipartiteDoubleCover_aut_decomp hconn hnb φ
    · exact ⟨g₁, g₂, fun heq ↦ hφ
        ((mem_canonicalDoubleCoverAut_doubleCoverPairAut_iff hpair).mpr heq), hpair⟩
    · exact ⟨g₁, g₂, fun heq ↦ hφ (mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
        ((mem_canonicalDoubleCoverAut_doubleCoverPairAut_iff hpair).mpr heq)), hpair⟩
  · rintro ⟨g₁, g₂, hne, hpair⟩ hstab
    exact hne ((mem_canonicalDoubleCoverAut_doubleCoverPairAut_iff hpair).mp
      ((isStable_iff.mp hstab) _))

private lemma completeGraph_connected_and_not_bipartite {V : Type*}
    (h3 : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (completeGraph V).Connected ∧ ¬ (completeGraph V).IsBipartite := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h3
  have : Nonempty V := ⟨a⟩
  refine ⟨⟨fun u v ↦ ?_⟩, fun ⟨col⟩ ↦ ?_⟩
  · by_cases huv : u = v
    · exact huv ▸ .refl u
    · exact Adj.reachable huv
  · have h01 : (col a).val ≠ (col b).val := fun h ↦ col.valid hab (Fin.ext h)
    have h02 : (col a).val ≠ (col c).val := fun h ↦ col.valid hac (Fin.ext h)
    have h12 : (col b).val ≠ (col c).val := fun h ↦ col.valid hbc (Fin.ext h)
    have ha := (col a).isLt; have hb := (col b).isLt; have hc := (col c).isLt
    omega

/-- Every complete graph on at least three vertices is stable (while `K_2` is bipartite and
unstable; see `not_isStable_completeGraph_fin_two`). -/
theorem isStable_completeGraph (V : Type*) (h3 : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (completeGraph V).IsStable := by
  obtain ⟨hconn, hnb⟩ := completeGraph_connected_and_not_bipartite h3
  by_contra hns
  obtain ⟨g₁, g₂, hne, hpair⟩ := (not_isStable_iff_exists_pairAut hconn hnb).mp hns
  exact hne (Equiv.ext fun v ↦ by_contra fun hgv ↦ (completeGraph V).irrefl ((hpair v v).mp hgv))

end Weichsel

/-! ### 5. Subgroup Support, Splitting Lemma, and Orbit Correspondence -/

section SupportAndSplitting

variable {V : Type*} {G : SimpleGraph V}

/-- The support of a permutation subgroup `H ≤ Equiv.Perm V`: the set of points not fixed by `H`.
-/
def permSubgroupSupport (H : Subgroup (Equiv.Perm V)) : Set V :=
  {v : V | ∃ g ∈ H, g v ≠ v}

/-- Definitional unfolding of `SimpleGraph.permSubgroupSupport`. -/
lemma permSubgroupSupport_def (H : Subgroup (Equiv.Perm V)) :
    permSubgroupSupport H = {v : V | ∃ g ∈ H, g v ≠ v} := rfl

/-- Membership characterization for `SimpleGraph.permSubgroupSupport`. -/
@[simp, grind =]
theorem mem_permSubgroupSupport_iff (H : Subgroup (Equiv.Perm V)) (v : V) :
    v ∈ permSubgroupSupport H ↔ ∃ g ∈ H, g v ≠ v := Iff.rfl

/-- A vertex outside `permSubgroupSupport H` is fixed by every element of `H`. -/
theorem fixed_of_notMem_permSubgroupSupport {H : Subgroup (Equiv.Perm V)} {v : V}
    (hv : v ∉ permSubgroupSupport H) {g : Equiv.Perm V} (hg : g ∈ H) : g v = v :=
  by_contra fun hne ↦ hv ⟨g, hg, hne⟩

/-- The support of `Subgroup.closure {g₁, g₂}` consists precisely of the points moved by `g₁` or
by `g₂`. -/
theorem permSubgroupSupport_closure_pair (g₁ g₂ : Equiv.Perm V) :
    permSubgroupSupport (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))) =
      {v : V | g₁ v ≠ v ∨ g₂ v ≠ v} := by
  ext v
  simp only [mem_permSubgroupSupport_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨g, hg, hgv⟩ ↦ by_contra fun hfix ↦ ?_,
    fun h ↦ h.elim (fun h1 ↦ ⟨g₁, Subgroup.subset_closure (by simp), h1⟩)
      (fun h2 ↦ ⟨g₂, Subgroup.subset_closure (by simp), h2⟩)⟩
  push Not at hfix
  refine hgv (Subgroup.closure_induction (p := fun k _ ↦ k v = v) ?_ rfl
    (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
    (fun x _ hx ↦ (congrArg (x⁻¹ : Equiv.Perm V) hx.symm).trans (x.symm_apply_apply v)) hg)
  rintro x (rfl | rfl) <;> [exact hfix.1; exact hfix.2]

/-- For a pair automorphism `(g₁, g₂)`, the neighborhood of `g₁ v` is the `g₂`-image of `N_G(v)`.
-/
theorem IsDoubleCoverPairAut.neighborSet_apply_left {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (v : V) :
    G.neighborSet (g₁ v) = g₂ '' G.neighborSet v := by
  ext w; simp only [mem_neighborSet, Set.mem_image]
  exact ⟨fun hadj ↦ ⟨g₂⁻¹ w, (h v (g₂⁻¹ w)).mp (by simpa using hadj), g₂.apply_symm_apply w⟩,
    fun ⟨u, hu, hwu⟩ ↦ hwu ▸ (h v u).mpr hu⟩

/-- For a pair automorphism `(g₁, g₂)`, the neighborhood of `g₂ v` is the `g₁`-image of `N_G(v)`.
-/
theorem IsDoubleCoverPairAut.neighborSet_apply_right {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (v : V) :
    G.neighborSet (g₂ v) = g₁ '' G.neighborSet v :=
  h.symm.neighborSet_apply_left v

/-- For every `g ∈ ⟨g₁, g₂⟩`, the neighborhoods of `g v` and `v` have the same intersection with
the fixed-point set `(permSubgroupSupport ⟨g₁, g₂⟩)ᶜ`. -/
theorem IsDoubleCoverPairAut.neighborSet_inter_fixed {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) {g : Equiv.Perm V}
    (hg : g ∈ Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))) (v : V) :
    G.neighborSet (g v) ∩ (permSubgroupSupport (Subgroup.closure ({g₁, g₂} : Set _)))ᶜ =
      G.neighborSet v ∩ (permSubgroupSupport (Subgroup.closure ({g₁, g₂} : Set _)))ᶜ := by
  set H := Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))
  set W := (permSubgroupSupport H)ᶜ
  have hgen : ∀ {k₁ k₂ : Equiv.Perm V}, G.IsDoubleCoverPairAut k₁ k₂ → k₂ ∈ H →
      ∀ u : V, G.neighborSet (k₁ u) ∩ W = G.neighborSet u ∩ W := fun hk hk₂ u ↦ by
    ext w; simp only [Set.mem_inter_iff, mem_neighborSet]
    exact and_congr_left fun hw ↦ by simpa [fixed_of_notMem_permSubgroupSupport hw hk₂] using hk u w
  refine Subgroup.closure_induction (p := fun k _ ↦
      ∀ u : V, G.neighborSet (k u) ∩ W = G.neighborSet u ∩ W) ?_ (fun _ ↦ rfl)
    (fun _ _ _ _ hx hy u ↦ by simpa using (hx _).trans (hy u))
    (fun x _ hx u ↦ by simpa using (hx (x⁻¹ u)).symm) hg v
  rintro x (rfl | rfl)
  · exact hgen h (Subgroup.subset_closure (by simp))
  · exact hgen h.symm (Subgroup.subset_closure (by simp))

/-- For a pair automorphism `(g₁, g₂)`, no vertex `v` is adjacent to `(g₂⁻¹ * g₁) v`. -/
theorem IsDoubleCoverPairAut.not_adj_inv_mul {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (v : V) :
    ¬ G.Adj v ((g₂⁻¹ * g₁) v) := fun hadj ↦
  G.irrefl ((g₂.apply_symm_apply (g₁ v)) ▸ (h v _).mpr hadj)

/-- For a pair automorphism `(g₁, g₂)`, no vertex `v` is adjacent to `(g₁ * g₂⁻¹) v`. -/
theorem IsDoubleCoverPairAut.not_adj_mul_inv {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (v : V) :
    ¬ G.Adj v ((g₁ * g₂⁻¹) v) := fun hadj ↦
  G.irrefl ((h (g₂⁻¹ v) (g₂⁻¹ v)).mp (by simpa [Equiv.Perm.coe_mul] using hadj.symm))

/-- In a twin-free graph, one coordinate of a pair automorphism is `1` if and only if the other is
`1`. -/
theorem IsDoubleCoverPairAut.eq_one_iff_of_isTwinFree {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (htf : G.IsTwinFree) :
    g₁ = 1 ↔ g₂ = 1 :=
  ⟨fun h1 ↦ by subst h1; exact Equiv.ext fun v ↦ htf (by simpa using h.neighborSet_apply_right v),
   fun h2 ↦ by subst h2; exact Equiv.ext fun v ↦ htf (by simpa using h.neighborSet_apply_left v)⟩

/-- In a twin-free graph, the two permutations in a pair automorphism have the same order. -/
theorem IsDoubleCoverPairAut.orderOf_eq_of_isTwinFree {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (htf : G.IsTwinFree) :
    orderOf g₁ = orderOf g₂ := by
  have hdvd : ∀ {k₁ k₂ : Equiv.Perm V}, G.IsDoubleCoverPairAut k₁ k₂ →
      orderOf k₁ ∣ orderOf k₂ := fun hk ↦
    orderOf_dvd_iff_pow_eq_one.mpr
      (((hk.pow (orderOf _)).eq_one_iff_of_isTwinFree htf).mpr (pow_orderOf_eq_one _))
  exact Nat.dvd_antisymm (hdvd h) (hdvd h.symm)

private lemma not_pairAut_on_three_set {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (htf : G.IsTwinFree) (hne : g₁ ≠ g₂)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsupp : permSubgroupSupport (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))) ⊆ {a, b, c}) :
    False := by
  set H := Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))
  have hg₁_mem : g₁ ∈ H := Subgroup.subset_closure (by simp)
  have hg₂_mem : g₂ ∈ H := Subgroup.subset_closure (by simp)
  have hg₁_ne1 : g₁ ≠ 1 := fun h1 ↦ hne (h1.trans ((h.eq_one_iff_of_isTwinFree htf).mp h1).symm)
  have hg₂_ne1 : g₂ ≠ 1 := fun h2 ↦ hg₁_ne1 ((h.eq_one_iff_of_isTwinFree htf).mpr h2)
  have hclosed : ∀ {k : Equiv.Perm V} {x : V}, k ∈ H → x ∈ ({a, b, c} : Set V) →
      k x ∈ ({a, b, c} : Set V) := fun {k x} hk hx ↦ by
    by_cases hkx : k x = x; · rwa [hkx]
    · exact hsupp ⟨k⁻¹, inv_mem hk, by simpa using fun e ↦ hkx e.symm⟩
  let f3 : Fin 3 → V := ![a, b, c]
  have hf3_inj : Function.Injective f3 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [f3, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at hij ⊢
  have hf3_mem : ∀ i : Fin 3, f3 i ∈ ({a, b, c} : Set V) := fun i ↦ by fin_cases i <;> simp [f3]
  have hf3_surj : ∀ x ∈ ({a, b, c} : Set V), ∃ i : Fin 3, f3 i = x := by
    rintro x (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  let restrict3 : H →* Equiv.Perm (Fin 3) :=
    { toFun := fun k ↦ Equiv.ofBijective
        (fun i ↦ Classical.choose (hf3_surj (k.val (f3 i)) (hclosed k.property (hf3_mem i))))
        (Finite.injective_iff_bijective.mp fun i j hij ↦ hf3_inj (k.val.injective
          ((Classical.choose_spec (hf3_surj (k.val (f3 i)) (hclosed k.property
              (hf3_mem i)))).symm.trans
            ((congrArg f3 hij).trans
              (Classical.choose_spec (hf3_surj (k.val (f3 j)) (hclosed k.property (hf3_mem j))))))))
      map_one' := Equiv.ext fun i ↦ hf3_inj
        (Classical.choose_spec (hf3_surj (f3 i) (hclosed (one_mem H) (hf3_mem i))))
      map_mul' := fun k₁ k₂ ↦ Equiv.ext fun i ↦ hf3_inj (by
        have h12 := Classical.choose_spec (hf3_surj ((k₁ * k₂).val (f3 i))
          (hclosed (mul_mem k₁.property k₂.property) (hf3_mem i)))
        have h2 := Classical.choose_spec (hf3_surj (k₂.val (f3 i)) (hclosed k₂.property
            (hf3_mem i)))
        have h1 := Classical.choose_spec (hf3_surj (k₁.val (f3 (Classical.choose
          (hf3_surj (k₂.val (f3 i)) (hclosed k₂.property (hf3_mem i)))))) (hclosed k₁.property
              (hf3_mem _)))
        exact h12.trans (by change k₁.val (k₂.val (f3 i)) = _; rw [← h2, ← h1]; rfl)) }
  have hact : ∀ (k : H) (i : Fin 3), f3 (restrict3 k i) = k.val (f3 i) := fun k i ↦
    Classical.choose_spec (hf3_surj (k.val (f3 i)) (hclosed k.property (hf3_mem i)))
  have hinj : Function.Injective restrict3 := fun k₁ k₂ hEq ↦ Subtype.ext <| Equiv.ext fun x ↦ by
    by_cases hx : x ∈ ({a, b, c} : Set V)
    · obtain ⟨i, rfl⟩ := hf3_surj x hx
      rw [← hact k₁ i, ← hact k₂ i]; exact congrArg f3 (DFunLike.congr_fun hEq i)
    · rw [fixed_of_notMem_permSubgroupSupport (fun hs ↦ hx (hsupp hs)) k₁.property,
        fixed_of_notMem_permSubgroupSupport (fun hs ↦ hx (hsupp hs)) k₂.property]
  let p₁ := restrict3 ⟨g₁, hg₁_mem⟩; let p₂ := restrict3 ⟨g₂, hg₂_mem⟩
  have hcheck : ∀ f0 f1 f2 g0 g1 g2 : Fin 3,
      let f : Fin 3 → Fin 3 := ![f0, f1, f2]; let g : Fin 3 → Fin 3 := ![g0, g1, g2]
      (∀ x y : Fin 3, f x = f y → x = y) → (∀ x y : Fin 3, g x = g y → x = y) →
      (∃ x : Fin 3, f x ≠ x) → (∃ x : Fin 3, g x ≠ x) → (∃ x : Fin 3, f x ≠ g x) →
      ((∀ x : Fin 3, f (f x) = x) ↔ (∀ x : Fin 3, g (g x) = x)) →
      ∀ i j : Fin 3, i ≠ j → f i = g j ∨ f j = g i := by decide
  have hfp : (![p₁ 0, p₁ 1, p₁ 2] : Fin 3 → Fin 3) = p₁ := funext fun x ↦ by fin_cases x <;> rfl
  have hfq : (![p₂ 0, p₂ 1, p₂ 2] : Fin 3 → Fin 3) = p₂ := funext fun x ↦ by fin_cases x <;> rfl
  have hex : ∀ r : Equiv.Perm (Fin 3), r ≠ 1 → ∃ x, r x ≠ x := fun r hr ↦ by
    by_contra hall; push Not at hall; exact hr (Equiv.ext hall)
  have hp_sq : (∀ x, p₁ (p₁ x) = x) ↔ (∀ x, p₂ (p₂ x) = x) := by
    have hpow : ∀ k : H, (∀ x, restrict3 k (restrict3 k x) = x) ↔ k.val ^ 2 = 1 := fun k ↦ by
      have : (∀ x, restrict3 k (restrict3 k x) = x) ↔ restrict3 k ^ 2 = 1 := by
        rw [sq, Equiv.ext_iff]; rfl
      rw [this, ← map_pow, ← map_one restrict3, hinj.eq_iff, Subtype.ext_iff]; rfl
    rw [hpow, hpow]; exact (h.pow 2).eq_one_iff_of_isTwinFree htf
  have hlink : ∀ i j : Fin 3, i ≠ j → p₁ i = p₂ j ∨ p₁ j = p₂ i := by
    have hres := hcheck (p₁ 0) (p₁ 1) (p₁ 2) (p₂ 0) (p₂ 1) (p₂ 2)
      (by rw [hfp]; exact fun _ _ e ↦ p₁.injective e)
      (by rw [hfq]; exact fun _ _ e ↦ p₂.injective e)
      (by rw [hfp]; exact hex p₁ fun h1 ↦
        hg₁_ne1 (congrArg Subtype.val (hinj (h1.trans (map_one restrict3).symm))))
      (by rw [hfq]; exact hex p₂ fun h2 ↦
        hg₂_ne1 (congrArg Subtype.val (hinj (h2.trans (map_one restrict3).symm))))
      (by rw [hfp, hfq]; by_contra hall; push Not at hall
          exact hne (congrArg Subtype.val (hinj (Equiv.ext hall))))
      (by rw [hfp, hfq]; exact hp_sq)
    rwa [hfp, hfq] at hres
  have hno_edge : ∀ i j : Fin 3, ¬ G.Adj (f3 i) (f3 j) := fun i j hadj ↦ by
    rcases hlink i j (fun e ↦ G.irrefl (e ▸ hadj)) with h1 | h1
    · have : g₁ (f3 i) = g₂ (f3 j) := by rw [← hact ⟨g₁, hg₁_mem⟩ i, ← hact ⟨g₂, hg₂_mem⟩ j, h1]
      exact G.irrefl (this ▸ (h (f3 i) (f3 j)).mpr hadj)
    · have : g₁ (f3 j) = g₂ (f3 i) := by rw [← hact ⟨g₁, hg₁_mem⟩ j, ← hact ⟨g₂, hg₂_mem⟩ i, h1]
      exact G.irrefl (this ▸ (h (f3 j) (f3 i)).mpr hadj.symm)
  obtain ⟨v, hv⟩ : ∃ v : V, g₁ v ≠ v := by
    by_contra hall; push Not at hall; exact hg₁_ne1 (Equiv.ext hall)
  have hN_inter := h.neighborSet_inter_fixed hg₁_mem v
  refine hv (htf <| Set.ext fun w ↦ ?_)
  by_cases hw : w ∈ permSubgroupSupport H
  · obtain ⟨i, hi⟩ := hf3_surj (g₁ v) (hclosed hg₁_mem (hsupp ⟨g₁, hg₁_mem, hv⟩))
    obtain ⟨j, hj⟩ := hf3_surj v (hsupp ⟨g₁, hg₁_mem, hv⟩)
    obtain ⟨k, hk⟩ := hf3_surj w (hsupp hw)
    simp only [mem_neighborSet]; rw [← hi, ← hj, ← hk]
    exact ⟨fun hadj ↦ (hno_edge i k hadj).elim, fun hadj ↦ (hno_edge j k hadj).elim⟩
  · have hw' := Set.ext_iff.mp hN_inter w
    exact ⟨fun h1 ↦ (hw'.mp ⟨h1, hw⟩).1, fun h2 ↦ (hw'.mpr ⟨h2, hw⟩).1⟩

/-- **Splitting Lemma (support lower bound)**: if `G` is twin-free and `(g₁, g₂)` is a
nondiagonal pair automorphism (`g₁ ≠ g₂`), then the support of `⟨g₁, g₂⟩` has cardinality at
least `4`. -/
theorem IsDoubleCoverPairAut.four_le_encard_support_of_isTwinFree {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (htf : G.IsTwinFree) (hne : g₁ ≠ g₂) :
    4 ≤ (permSubgroupSupport (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V)))).encard := by
  by_contra hlt; push Not at hlt
  set H := Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))
  set S := permSubgroupSupport H
  have hfin : S.Finite := Set.encard_lt_top_iff.mp (lt_trans hlt (by decide))
  have hcard : S.ncard ≤ 3 :=
    Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp (by rwa [hfin.cast_ncard_eq]))
  have hg₁_mem : g₁ ∈ H := Subgroup.subset_closure (by simp)
  have hg₂_mem : g₂ ∈ H := Subgroup.subset_closure (by simp)
  have hg₁_ne1 : g₁ ≠ 1 := fun h1 ↦ hne (h1.trans ((h.eq_one_iff_of_isTwinFree htf).mp h1).symm)
  obtain ⟨a, ha⟩ : ∃ a : V, g₁ a ≠ a := by
    by_contra hall; push Not at hall; exact hg₁_ne1 (Equiv.ext hall)
  have haS : a ∈ S := ⟨g₁, hg₁_mem, ha⟩
  have hbS : g₁ a ∈ S := ⟨g₁⁻¹, inv_mem hg₁_mem, by simpa using ha.symm⟩
  have hab : a ≠ g₁ a := ha.symm
  have htwo : 2 ≤ S.ncard := (Set.ncard_pair hab) ▸
    Set.ncard_le_ncard (by rintro x (rfl | rfl) <;> assumption) hfin
  rcases (by omega : S.ncard = 2 ∨ S.ncard = 3) with hc2 | hc3
  · have hSeq : S = {a, g₁ a} := (Set.eq_of_subset_of_ncard_le
      (by rintro x (rfl | rfl) <;> assumption) (by rw [hc2, Set.ncard_pair hab]) hfin).symm
    have hg₂_ne1 : g₂ ≠ 1 := fun h2 ↦ hg₁_ne1 ((h.eq_one_iff_of_isTwinFree htf).mpr h2)
    have hswap : ∀ k ∈ H, k ≠ 1 → k a = g₁ a ∧ k (g₁ a) = a := fun k hk hkne ↦ by
      have hmem : ∀ x ∈ ({a, g₁ a} : Set V), k x ∈ ({a, g₁ a} : Set V) := fun x hx ↦ by
        by_cases hkx : k x = x; · rwa [hkx]
        · rw [← hSeq]; exact ⟨k⁻¹, inv_mem hk, by simpa using fun e ↦ hkx e.symm⟩
      rcases hmem a (Or.inl rfl) with h1 | h1 <;> rcases hmem (g₁ a) (Or.inr rfl) with h2 | h2
      · exact (hab (k.injective (h1.trans h2.symm))).elim
      · exfalso; apply hkne; ext x
        by_cases hx : x ∈ S
        · rw [hSeq] at hx; rcases hx with rfl | rfl <;> assumption
        · exact fixed_of_notMem_permSubgroupSupport hx hk
      · exact ⟨h1, h2⟩
      · exact (hab (k.injective (h1.trans h2.symm))).elim
    have h1 := hswap g₁ hg₁_mem hg₁_ne1; have h2 := hswap g₂ hg₂_mem hg₂_ne1
    refine hne (Equiv.ext fun x ↦ ?_)
    by_cases hx : x ∈ S
    · rw [hSeq] at hx; rcases hx with rfl | rfl <;> [exact h1.1.trans h2.1.symm;
        exact h1.2.trans h2.2.symm]
    · rw [fixed_of_notMem_permSubgroupSupport hx hg₁_mem,
        fixed_of_notMem_permSubgroupSupport hx hg₂_mem]
  · have hdiff : (S \ {a, g₁ a}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle := Set.ncard_le_ncard hempty (Set.toFinite _)
      rw [hc3, Set.ncard_pair hab] at hle; omega
    obtain ⟨c, hcS, hcnot⟩ := hdiff
    have hac : a ≠ c := fun h' ↦ hcnot (h' ▸ Or.inl rfl)
    have hbc : g₁ a ≠ c := fun h' ↦ hcnot (h' ▸ Or.inr rfl)
    have hSeq : S = {a, g₁ a, c} := (Set.eq_of_subset_of_ncard_le
      (by rintro x (rfl | rfl | rfl) <;> assumption)
      (by rw [hc3, Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]) hfin).symm
    exact not_pairAut_on_three_set h htf hne hab hac hbc hSeq.subset

/-- Finite-vertex `Set.ncard` version of the splitting lemma support bound. -/
theorem IsDoubleCoverPairAut.four_le_ncard_support_of_isTwinFree [Finite V] {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (htf : G.IsTwinFree) (hne : g₁ ≠ g₂) :
    4 ≤ (permSubgroupSupport (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V)))).ncard := by
  have h4 := h.four_le_encard_support_of_isTwinFree htf hne
  rw [← (Set.toFinite _).cast_ncard_eq] at h4
  exact ENat.natCast_le_natCast.mp h4

private lemma exists_mem_closure_apply_inl_aux {M : Type*} [Group M]
    (φ : M →* Equiv.Perm (V ⊕ V)) (g₁ g₂ : Equiv.Perm V) (a b : M)
    (ha_inl : ∀ w : V, φ a (.inl w) = .inl (g₁ w)) (ha_inr : ∀ w : V, φ a (.inr w) = .inr (g₂ w))
    (hb_inl : ∀ w : V, φ b (.inl w) = .inr w) (hb_inr : ∀ w : V, φ b (.inr w) = .inl w)
    {g : Equiv.Perm V} (hg : g ∈ Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))) (v : V) :
    ∃ σ ∈ Subgroup.closure ({a, b} : Set M), φ σ (.inl v) = .inl (g v) := by
  set K := Subgroup.closure ({a, b} : Set M)
  have haK : a ∈ K := Subgroup.subset_closure (by simp)
  have hbK : b ∈ K := Subgroup.subset_closure (by simp)
  refine Subgroup.closure_induction (p := fun k _ ↦
      ∀ w : V, ∃ σ ∈ K, φ σ (.inl w) = .inl (k w))
    ?_ (fun _ ↦ ⟨1, one_mem K, by simp⟩) ?_ ?_ hg v
  · rintro x (rfl | rfl) w
    · exact ⟨a, haK, ha_inl w⟩
    · exact ⟨b * a * b, mul_mem (mul_mem hbK haK) hbK, by simp [map_mul, hb_inl, ha_inr, hb_inr]⟩
  · intro x y _ _ hx hy w
    obtain ⟨σ₁, hσ₁, h₁⟩ := hx (y w); obtain ⟨σ₂, hσ₂, h₂⟩ := hy w
    exact ⟨σ₁ * σ₂, mul_mem hσ₁ hσ₂, by simp [map_mul, h₂, h₁]⟩
  · intro x _ hx w
    obtain ⟨σ, hσ, h₁⟩ := hx (x⁻¹ w)
    refine ⟨σ⁻¹, inv_mem hσ, ?_⟩
    have h' : φ σ (.inl (x⁻¹ w)) = .inl w := by simpa using h₁
    rw [map_inv, ← h']; exact (φ σ).symm_apply_apply _

/-- **Orbit Lemma (left copy)**: the orbit of `Sum.inl v` under
`H* = Subgroup.closure {Equiv.sumCongr g₁ g₂, Equiv.sumComm V V}` is
`Sum.inl '' orbit H v ∪ Sum.inr '' orbit H v` where `H = Subgroup.closure {g₁, g₂}`. -/
theorem orbit_doubleCoverPairGroup_inl (g₁ g₂ : Equiv.Perm V) (v : V) :
    MulAction.orbit
        (Subgroup.closure ({Equiv.sumCongr g₁ g₂, Equiv.sumComm V V} : Set (Equiv.Perm (V ⊕ V))))
        (.inl v) =
      Sum.inl '' MulAction.orbit (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))) v ∪
        Sum.inr '' MulAction.orbit (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))) v := by
  set H := Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))
  set Hstar := Subgroup.closure
    ({Equiv.sumCongr g₁ g₂, Equiv.sumComm V V} : Set (Equiv.Perm (V ⊕ V)))
  have hgen_swap : Equiv.sumComm V V ∈ Hstar := Subgroup.subset_closure (by simp)
  ext z
  simp only [MulAction.mem_orbit_iff, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨⟨σ, hσ⟩, rfl⟩
    let S : Set (V ⊕ V) := {x | ∃ k : H, x = .inl (k • v) ∨ x = .inr (k • v)}
    have hpres : ∀ s ∈ Hstar, ∀ x : V ⊕ V, x ∈ S → s x ∈ S := fun s hs ↦ by
      refine Subgroup.closure_induction
        (p := fun s _ ↦ (∀ x, x ∈ S → s x ∈ S) ∧ (∀ x, x ∈ S → s⁻¹ x ∈ S))
        ?_ ⟨fun _ h ↦ h, fun _ h ↦ h⟩
        (fun _ _ _ _ h1 h2 ↦ ⟨fun x hx ↦ h1.1 _ (h2.1 x hx), fun x hx ↦ h2.2 _ (h1.2 x hx)⟩)
        (fun _ _ h1 ↦ ⟨h1.2, fun x hx ↦ by simpa using h1.1 x hx⟩) hs |>.1
      rintro τ (rfl | rfl)
      · refine ⟨fun x ⟨⟨k, hk⟩, hx⟩ ↦ ?_, fun x ⟨⟨k, hk⟩, hx⟩ ↦ ?_⟩ <;> rcases hx with rfl | rfl
        · exact ⟨⟨g₁ * k, mul_mem (Subgroup.subset_closure (by simp)) hk⟩, Or.inl rfl⟩
        · exact ⟨⟨g₂ * k, mul_mem (Subgroup.subset_closure (by simp)) hk⟩, Or.inr rfl⟩
        · exact ⟨⟨g₁⁻¹ * k, mul_mem (inv_mem (Subgroup.subset_closure (by simp))) hk⟩, Or.inl rfl⟩
        · exact ⟨⟨g₂⁻¹ * k, mul_mem (inv_mem (Subgroup.subset_closure (by simp))) hk⟩, Or.inr rfl⟩
      · exact ⟨fun x ⟨k, hx⟩ ↦ ⟨k, hx.elim (fun e ↦ Or.inr (e ▸ rfl)) (fun e ↦ Or.inl (e ▸ rfl))⟩,
          fun x ⟨k, hx⟩ ↦ ⟨k, hx.elim (fun e ↦ Or.inr (e ▸ rfl)) (fun e ↦ Or.inl (e ▸ rfl))⟩⟩
    obtain ⟨k, hk | hk⟩ := hpres σ hσ (.inl v) ⟨1, Or.inl rfl⟩
    · exact Or.inl ⟨k • v, ⟨k, rfl⟩, hk.symm⟩
    · exact Or.inr ⟨k • v, ⟨k, rfl⟩, hk.symm⟩
  · rintro (⟨u, ⟨⟨k, hk⟩, hku⟩, rfl⟩ | ⟨u, ⟨⟨k, hk⟩, hku⟩, rfl⟩)
    · obtain ⟨σ, hσ, hσv⟩ := exists_mem_closure_apply_inl_aux (MonoidHom.id _) g₁ g₂
        (Equiv.sumCongr g₁ g₂) (Equiv.sumComm V V)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hk v
      exact ⟨⟨σ, hσ⟩, hσv.trans (congrArg Sum.inl hku)⟩
    · obtain ⟨σ, hσ, hσv⟩ := exists_mem_closure_apply_inl_aux (MonoidHom.id _) g₁ g₂
        (Equiv.sumCongr g₁ g₂) (Equiv.sumComm V V)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hk v
      exact ⟨⟨Equiv.sumComm V V * σ, mul_mem hgen_swap hσ⟩, by
        change Equiv.sumComm V V (σ (.inl v)) = .inr u
        rw [show σ (.inl v) = .inl (k v) from hσv]; exact congrArg Sum.inr hku⟩

/-- **Orbit Lemma (right copy)**: the orbit of `Sum.inr v` under
`H* = Subgroup.closure {Equiv.sumCongr g₁ g₂, Equiv.sumComm V V}` is
`Sum.inl '' orbit H v ∪ Sum.inr '' orbit H v` where `H = Subgroup.closure {g₁, g₂}`. -/
theorem orbit_doubleCoverPairGroup_inr (g₁ g₂ : Equiv.Perm V) (v : V) :
    MulAction.orbit
        (Subgroup.closure ({Equiv.sumCongr g₁ g₂, Equiv.sumComm V V} : Set (Equiv.Perm (V ⊕ V))))
        (.inr v) =
      Sum.inl '' MulAction.orbit (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))) v ∪
        Sum.inr '' MulAction.orbit (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))) v := by
  set Hstar := Subgroup.closure
    ({Equiv.sumCongr g₁ g₂, Equiv.sumComm V V} : Set (Equiv.Perm (V ⊕ V)))
  have hmem : (⟨Equiv.sumComm V V, Subgroup.subset_closure (by simp)⟩ : Hstar) •
      (Sum.inl v : V ⊕ V) = .inr v := rfl
  rw [← hmem, MulAction.orbit_smul]
  exact orbit_doubleCoverPairGroup_inl g₁ g₂ v

/-- Corollary of the orbit lemma for a pair automorphism `(g₁, g₂)` of `G`: if `u` lies in the
`⟨g₁, g₂⟩`-orbit of `v`, then there exists `σ ∈ Subgroup.closure {doubleCoverPairAut h, τ}` mapping
`.inl v` to `.inl u`, and in particular the neighborhood of `u` is transported by `σ`. -/
theorem IsDoubleCoverPairAut.exists_mem_closure_apply_inl {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) {u v : V}
    (hu : u ∈ MulAction.orbit (Subgroup.closure ({g₁, g₂} : Set (Equiv.Perm V))) v) :
    ∃ σ ∈ Subgroup.closure
        ({G.doubleCoverPairAut h, G.bipartiteDoubleCoverSwap} :
          Set (G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover)),
      σ (.inl v) = .inl u := by
  let toPerm : (G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover) →* Equiv.Perm (V ⊕ V) :=
    { toFun := fun σ ↦ σ.toEquiv, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  obtain ⟨⟨k, hk⟩, hkv⟩ := MulAction.mem_orbit_iff.mp hu
  obtain ⟨σ, hσ, hσv⟩ := exists_mem_closure_apply_inl_aux toPerm g₁ g₂
    (G.doubleCoverPairAut h) G.bipartiteDoubleCoverSwap
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hk v
  exact ⟨σ, hσ, hσv.trans (congrArg Sum.inl hkv)⟩

end SupportAndSplitting

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: `completeGraph (Fin 4)` is stable. -/
theorem isStable_completeGraph_fin_four : (completeGraph (Fin 4)).IsStable :=
  isStable_completeGraph (Fin 4) ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- Sharpness witness: `completeGraph (Fin 2)` is bipartite and unstable (its bipartite double
cover consists of two disjoint edges). -/
theorem not_isStable_completeGraph_fin_two : ¬ (completeGraph (Fin 2)).IsStable := by
  let φFun : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2
    | .inl 0 => .inl 0 | .inr 1 => .inr 1 | .inr 0 => .inl 1 | .inl 1 => .inr 0
  let φ : (completeGraph (Fin 2)).bipartiteDoubleCover ≃g
      (completeGraph (Fin 2)).bipartiteDoubleCover :=
    { toEquiv := ⟨φFun, φFun,
        fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl,
        fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl⟩
      map_rel_iff' := by rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide }
  intro hstab
  obtain ⟨ψ, hψ | hψ⟩ := ((completeGraph (Fin 2)).mem_canonicalDoubleCoverAut_iff φ).mp
    ((isStable_iff.mp hstab) φ)
  · exact Sum.inr_ne_inl (DFunLike.congr_fun hψ (.inl 1))
  · exact Sum.inl_ne_inr (DFunLike.congr_fun hψ (.inl 0))

/-- Non-vacuity witness: the empty graph on `Fin 2` has twins. -/
theorem hasTwins_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).HasTwins :=
  ⟨0, 1, by decide, by ext x; simp⟩

/-- Non-vacuity witness: the empty graph on `Fin 2` is not stable. -/
theorem not_isStable_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).IsStable :=
  not_isStable_of_hasTwins hasTwins_bot_fin_two

/-- Non-vacuity witness: `completeGraph (Fin 2)` is twin-free. -/
theorem isTwinFree_completeGraph_fin_two : (completeGraph (Fin 2)).IsTwinFree :=
  isTwinFree_completeGraph (Fin 2)

/-- Positive witness for Weichsel's theorem: `K_3.bipartiteDoubleCover` is connected. -/
theorem connected_bipartiteDoubleCover_completeGraph_fin_three :
    (completeGraph (Fin 3)).bipartiteDoubleCover.Connected :=
  (connected_bipartiteDoubleCover_iff _).mpr
    (completeGraph_connected_and_not_bipartite ⟨0, 1, 2, by decide, by decide, by decide⟩)

/-- Negative witness for Weichsel's theorem: `(pathGraph 3).bipartiteDoubleCover` is disconnected
because `pathGraph 3` is bipartite. -/
theorem not_connected_bipartiteDoubleCover_pathGraph_three :
    ¬ (pathGraph 3).bipartiteDoubleCover.Connected := by
  rw [connected_bipartiteDoubleCover_iff]
  exact fun ⟨_, hnb⟩ ↦ hnb (IsBipartite.pathGraph 3)

end Witnesses

end SimpleGraph
