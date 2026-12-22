/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DoubleCover
public import PaperLib.Combinatorics.SimpleGraph.PairStability.SymmGraph

import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components
import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound

/-!
# Pair Stability, Necessary Conditions, and Instability Taxonomy

This module defines direct-product pair stability `SimpleGraph.IsPairStable` on `SimpleGraph`,
establishes the isomorphism between `Aut(G) × Aut(H)` and `G.canonicalProdAut H`, proves the
unconditional bridge `SimpleGraph.isStable_iff_isPairStable_completeGraph_fin_two` for `H = K_2`,
verifies the necessary conditions for pair stability, defines `SimpleGraph.IsNontriviallyUnstable`,
`SimpleGraph.IsTriviallyUnstable`, and their single-graph counterparts, proves the `R`-thick
criteria for double-cover pair automorphisms, and provides boundary/bipartite sharpness witnesses.

## Main declarations

* `SimpleGraph.prodAutToTensorProd`, `SimpleGraph.prodAutToTensorProd_def`,
  `SimpleGraph.prodAutToTensorProd_apply`, `SimpleGraph.injective_prodAutToTensorProd`:
  canonical embedding `Aut(G) × Aut(H) →* Aut(G.tensorProd H)`.
* `SimpleGraph.canonicalProdAut`, `SimpleGraph.canonicalProdAut_def`,
  `SimpleGraph.mem_canonicalProdAut_iff`: the canonical product automorphism subgroup.
* `SimpleGraph.IsPairStable`, `SimpleGraph.isPairStable_def`, `SimpleGraph.isPairStable_iff`,
  `SimpleGraph.isPairStable_comm`, `SimpleGraph.Iso.isPairStable_iff`,
  `SimpleGraph.isPairStable_iff_nonempty_mulEquiv`: pair stability and finite-group isomorphism
  characterization.
* `SimpleGraph.bipartiteDoubleCoverIsoTensorProd`,
  `SimpleGraph.bipartiteDoubleCoverIsoTensorProd_inl`,
  `SimpleGraph.bipartiteDoubleCoverIsoTensorProd_inr`,
  `SimpleGraph.bipartiteDoubleCoverIsoTensorProd_symm_zero`,
  `SimpleGraph.bipartiteDoubleCoverIsoTensorProd_symm_one`,
  `SimpleGraph.isStable_iff_isPairStable_completeGraph_fin_two`: equivalence between single-graph
  stability and pair stability with `completeGraph (Fin 2)`.
* `SimpleGraph.IsDoubleCoverPairAut.not_isTwinFree_of_eq_one`,
  `SimpleGraph.IsDoubleCoverPairAut.not_isTwinFree_of_exists_iso`: `R`-thickness criteria for
  nontrivial double-cover pair automorphisms.
* `SimpleGraph.areCoprime_of_isPairStable`, `SimpleGraph.isTwinFree_left_of_isPairStable`,
  `SimpleGraph.isTwinFree_right_of_isPairStable`, `SimpleGraph.connected_of_isPairStable`,
  `SimpleGraph.not_isBipartite_of_isPairStable`: necessary conditions for pair stability.
* `SimpleGraph.IsNontriviallyUnstable`, `SimpleGraph.IsTriviallyUnstable`,
  `SimpleGraph.IsGraphNontriviallyUnstable`, `SimpleGraph.IsGraphTriviallyUnstable`,
  `SimpleGraph.isNontriviallyUnstable_completeGraph_fin_two_iff`,
  `SimpleGraph.isTriviallyUnstable_completeGraph_fin_two_iff`: instability taxonomy and `K_2`
  consistency.
* Sharpness witnesses: `SimpleGraph.isPairStable_bot_fin_one_bot_fin_two`,
  `SimpleGraph.forall_eq_of_isDoubleCoverPairAut_completeGraph_fin_two`.

## References

* Yan-Li Qin, Binzhou Xia, Sanming Zhou, *Stability of graph pairs involving vertex-transitive
  graphs*, arXiv:2210.06777 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open scoped PaperLib.SimpleGraph.SymmGraph

namespace SimpleGraph

open PaperLib.SimpleGraph (SymmGraph AreCoprime areCoprime_iff
  areCoprime_of_not_isBipartite_completeGraph_fin_two ofSimpleGraph)

/-! ### 1. Product Automorphisms and Pair Stability -/

section ProductStability

variable {V W V' W' : Type*}

/-- Canonical group homomorphism embedding `Aut(G) × Aut(H)` into `Aut(G.tensorProd H)`. -/
def prodAutToTensorProd (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ≃g G) × (H ≃g H) →* (G.tensorProd H ≃g G.tensorProd H) where
  toFun p := Iso.tensorProdCongr p.1 p.2
  map_one' := by ext x <;> rfl
  map_mul' _ _ := by ext x <;> rfl

/-- Definitional expansion of `SimpleGraph.prodAutToTensorProd`. -/
lemma prodAutToTensorProd_def (G : SimpleGraph V) (H : SimpleGraph W) (p : (G ≃g G) × (H ≃g H)) :
    G.prodAutToTensorProd H p = Iso.tensorProdCongr p.1 p.2 := rfl

/-- Evaluation of `SimpleGraph.prodAutToTensorProd` at `(φ, ψ)` and `(v, w)`. -/
@[simp, grind =]
theorem prodAutToTensorProd_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (φ : G ≃g G) (ψ : H ≃g H) (x : V × W) :
    G.prodAutToTensorProd H (φ, ψ) x = (φ x.1, ψ x.2) := rfl

/-- On nonempty vertex types `V` and `W`, `SimpleGraph.prodAutToTensorProd` is injective. -/
theorem injective_prodAutToTensorProd [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Function.Injective (G.prodAutToTensorProd H) := by
  rintro ⟨φ₁, ψ₁⟩ ⟨φ₂, ψ₂⟩ heq
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  ext v
  · exact congrArg Prod.fst (DFunLike.congr_fun heq (v, w₀))
  · exact congrArg Prod.snd (DFunLike.congr_fun heq (v₀, v))

/-- The canonical subgroup of `Aut(G.tensorProd H)` arising as the image of `Aut(G) × Aut(H)`. -/
def canonicalProdAut (G : SimpleGraph V) (H : SimpleGraph W) :
    Subgroup (G.tensorProd H ≃g G.tensorProd H) :=
  (G.prodAutToTensorProd H).range

/-- Definitional unfolding of `SimpleGraph.canonicalProdAut`. -/
lemma canonicalProdAut_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.canonicalProdAut H = (G.prodAutToTensorProd H).range := rfl

/-- Membership characterization for `SimpleGraph.canonicalProdAut`. -/
@[simp, grind =]
theorem mem_canonicalProdAut_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (σ : G.tensorProd H ≃g G.tensorProd H) :
    σ ∈ G.canonicalProdAut H ↔
      ∃ (φ : G ≃g G) (ψ : H ≃g H), σ = Iso.tensorProdCongr φ ψ := by
  simp only [canonicalProdAut_def, MonoidHom.mem_range, Prod.exists, prodAutToTensorProd_def]
  exact exists₂_congr fun _ _ ↦ eq_comm

/-- A graph pair `(G, H)` is *pair-stable* if every automorphism of `G.tensorProd H` belongs to
the canonical automorphism subgroup `G.canonicalProdAut H`. -/
def IsPairStable (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  G.canonicalProdAut H = ⊤

/-- Definitional unfolding of `SimpleGraph.IsPairStable`. -/
lemma isPairStable_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsPairStable H = (G.canonicalProdAut H = ⊤) := rfl

/-- Characterization of `SimpleGraph.IsPairStable` in terms of product automorphisms. -/
@[grind =]
theorem isPairStable_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsPairStable H ↔
      ∀ σ : G.tensorProd H ≃g G.tensorProd H,
        ∃ (φ : G ≃g G) (ψ : H ≃g H), σ = Iso.tensorProdCongr φ ψ := by
  rw [isPairStable_def, Subgroup.eq_top_iff']
  exact forall_congr' fun σ ↦ mem_canonicalProdAut_iff G H σ

private lemma isPairStable_of_comm {A : Type u} {B : Type v}
    {X : SimpleGraph A} {Y : SimpleGraph B} (hXY : X.IsPairStable Y) : Y.IsPairStable X := by
  rw [isPairStable_iff] at hXY ⊢
  intro σ
  let σ' : X.tensorProd Y ≃g X.tensorProd Y :=
    (Iso.tensorProdComm.trans σ).trans Iso.tensorProdComm
  obtain ⟨φ, ψ, hσ'⟩ := hXY σ'
  refine ⟨ψ, φ, RelIso.ext fun ⟨b, a⟩ ↦ ?_⟩
  have h1 := DFunLike.congr_fun hσ' (a, b)
  exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)

/-- Pair stability is symmetric in its two graph factors. -/
theorem isPairStable_comm (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsPairStable H ↔ H.IsPairStable G :=
  ⟨isPairStable_of_comm, isPairStable_of_comm⟩

private lemma Iso.isPairStable_mp {A A' B B' : Type*} {X : SimpleGraph A} {X' : SimpleGraph A'}
    {Y : SimpleGraph B} {Y' : SimpleGraph B'} (f : X ≃g X') (g : Y ≃g Y')
    (hXY : X.IsPairStable Y) : X'.IsPairStable Y' := by
  rw [isPairStable_iff] at hXY ⊢
  intro σ
  let e : X.tensorProd Y ≃g X'.tensorProd Y' := Iso.tensorProdCongr f g
  let σ' : X.tensorProd Y ≃g X.tensorProd Y := (e.trans σ).trans e.symm
  obtain ⟨φ, ψ, hσ'⟩ := hXY σ'
  refine ⟨(f.symm.trans φ).trans f, (g.symm.trans ψ).trans g, RelIso.ext fun ⟨a', b'⟩ ↦ ?_⟩
  have h1 := DFunLike.congr_fun hσ' (f.symm a', g.symm b')
  have ha0 : (e (σ' (f.symm a', g.symm b'))).1 = (σ (a', b')).1 := by
    change f (f.symm (σ (f (f.symm a'), g (g.symm b'))).1) = (σ (a', b')).1
    rw [f.apply_symm_apply, g.apply_symm_apply, f.apply_symm_apply]
  have hb0 : (e (σ' (f.symm a', g.symm b'))).2 = (σ (a', b')).2 := by
    change g (g.symm (σ (f (f.symm a'), g (g.symm b'))).2) = (σ (a', b')).2
    rw [f.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply]
  have ha : (σ (a', b')).1 = f (φ (f.symm a')) := by
    rw [← ha0]
    exact congrArg (fun x : A × B ↦ f x.1) h1
  have hb : (σ (a', b')).2 = g (ψ (g.symm b')) := by
    rw [← hb0]
    exact congrArg (fun x : A × B ↦ g x.2) h1
  exact Prod.ext ha hb

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsPairStable`. -/
theorem Iso.isPairStable_iff {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    G.IsPairStable H ↔ G'.IsPairStable H' :=
  ⟨Iso.isPairStable_mp eG eH, Iso.isPairStable_mp eG.symm eH.symm⟩

/-- On finite nonempty graphs, pair stability `G.IsPairStable H` is equivalent to the existence of
a group isomorphism `(G ≃g G) × (H ≃g H) ≃* (G.tensorProd H ≃g G.tensorProd H)`. -/
theorem isPairStable_iff_nonempty_mulEquiv [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsPairStable H ↔
      Nonempty (((G ≃g G) × (H ≃g H)) ≃* (G.tensorProd H ≃g G.tensorProd H)) := by
  constructor
  · intro hstab
    have hbij : Function.Bijective (G.prodAutToTensorProd H) := by
      refine ⟨injective_prodAutToTensorProd G H, fun σ ↦ ?_⟩
      obtain ⟨φ, ψ, rfl⟩ := isPairStable_iff.mp hstab σ
      exact ⟨(φ, ψ), rfl⟩
    exact ⟨MulEquiv.ofBijective (G.prodAutToTensorProd H) hbij⟩
  · rintro ⟨e⟩
    have : Finite (Equiv.Perm V) := inferInstance
    have : Finite (G ≃g G) := Finite.of_injective (fun φ : G ≃g G ↦ φ.toEquiv)
      RelIso.toEquiv_injective
    have : Finite (H ≃g H) := Finite.of_injective (fun ψ : H ≃g H ↦ ψ.toEquiv)
      RelIso.toEquiv_injective
    have : Finite (G.tensorProd H ≃g G.tensorProd H) :=
      Finite.of_injective (fun σ : G.tensorProd H ≃g G.tensorProd H ↦ σ.toEquiv)
        RelIso.toEquiv_injective
    have hcard_eq : Nat.card ((G ≃g G) × (H ≃g H)) =
        Nat.card (G.tensorProd H ≃g G.tensorProd H) := Nat.card_congr e.toEquiv
    have hrange : Nat.card (G.canonicalProdAut H) =
        Nat.card ((G ≃g G) × (H ≃g H)) := by
      rw [canonicalProdAut_def]
      exact (Nat.card_congr
        (Equiv.ofInjective (G.prodAutToTensorProd H)
          (injective_prodAutToTensorProd G H))).symm
    exact Subgroup.eq_top_of_le_card _ (by rw [hrange, hcard_eq])

/-- Canonical isomorphism between `G.bipartiteDoubleCover` and
`G.tensorProd (completeGraph (Fin 2))`. -/
def bipartiteDoubleCoverIsoTensorProd (G : SimpleGraph V) :
    G.bipartiteDoubleCover ≃g G.tensorProd (completeGraph (Fin 2)) where
  toEquiv :=
    { toFun := fun | .inl v => (v, 0) | .inr v => (v, 1)
      invFun := fun (v, i) ↦ if i = 0 then .inl v else .inr v
      left_inv := by rintro (v | v) <;> rfl
      right_inv := by rintro ⟨v, i⟩; fin_cases i <;> rfl }
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp

@[simp, grind =]
theorem bipartiteDoubleCoverIsoTensorProd_inl (G : SimpleGraph V) (v : V) :
    G.bipartiteDoubleCoverIsoTensorProd (.inl v) = (v, 0) := rfl

@[simp, grind =]
theorem bipartiteDoubleCoverIsoTensorProd_inr (G : SimpleGraph V) (v : V) :
    G.bipartiteDoubleCoverIsoTensorProd (.inr v) = (v, 1) := rfl

@[simp, grind =]
theorem bipartiteDoubleCoverIsoTensorProd_symm_zero (G : SimpleGraph V) (v : V) :
    G.bipartiteDoubleCoverIsoTensorProd.symm (v, 0) = .inl v := rfl

@[simp, grind =]
theorem bipartiteDoubleCoverIsoTensorProd_symm_one (G : SimpleGraph V) (v : V) :
    G.bipartiteDoubleCoverIsoTensorProd.symm (v, 1) = .inr v := rfl

private lemma aut_completeGraph_fin_two (σ : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) :
    σ = 1 ∨ σ = Iso.completeGraph (Equiv.swap (0 : Fin 2) 1) := by
  have h1ne : σ 1 ≠ σ 0 := fun he ↦ absurd (σ.injective he) Fin.zero_ne_one.symm
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases h01 (σ 0) with h0 | h0 <;> rcases h01 (σ 1) with h1 | h1
  · exact absurd (h1.trans h0.symm) h1ne
  · left; exact RelIso.ext fun i ↦ by fin_cases i <;> assumption
  · right; exact RelIso.ext fun i ↦ by
      fin_cases i
      · exact h0.trans (by decide)
      · exact h1.trans (by decide)
  · exact absurd (h1.trans h0.symm) h1ne

private lemma conj_bipartiteDoubleCoverIso_pair (G : SimpleGraph V) (φ : G ≃g G) (b : Bool) :
    let e := bipartiteDoubleCoverIsoTensorProd G
    let τ := if b then Iso.completeGraph (Equiv.swap (0 : Fin 2) 1) else 1
    let σ' := if b then G.bipartiteDoubleCoverSwap * G.autToBipartiteDoubleCover φ
              else G.autToBipartiteDoubleCover φ
    ((e.symm.trans σ').trans e = Iso.tensorProdCongr φ τ) ∧
      ((e.trans (Iso.tensorProdCongr φ τ)).trans e.symm = σ') := by
  cases b <;> refine ⟨RelIso.ext fun ⟨v, i⟩ ↦ ?_, RelIso.ext ?_⟩
  · fin_cases i <;> rfl
  · rintro (v | v) <;> rfl
  · fin_cases i <;> rfl
  · rintro (v | v) <;> rfl

/-- Graph stability `G.IsStable` coincides unconditionally with pair stability of
`(G, completeGraph (Fin 2))`. -/
theorem isStable_iff_isPairStable_completeGraph_fin_two (G : SimpleGraph V) :
    G.IsStable ↔ G.IsPairStable (completeGraph (Fin 2)) := by
  let e := bipartiteDoubleCoverIsoTensorProd G
  rw [isStable_iff, isPairStable_iff]
  constructor
  · intro hG σ
    let σ' : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover := (e.trans σ).trans e.symm
    have heq : (e.symm.trans σ').trans e = σ := RelIso.ext fun x ↦ by
      change e (e.symm (σ (e (e.symm x)))) = σ x
      rw [e.apply_symm_apply, e.apply_symm_apply]
    obtain ⟨ψ, hψ | hψ⟩ := (G.mem_canonicalDoubleCoverAut_iff σ').mp (hG σ')
    · refine ⟨ψ, 1, ?_⟩
      rw [← heq, hψ]
      exact (conj_bipartiteDoubleCoverIso_pair G ψ false).1
    · refine ⟨ψ, Iso.completeGraph (Equiv.swap 0 1), ?_⟩
      rw [← heq, hψ]
      exact (conj_bipartiteDoubleCoverIso_pair G ψ true).1
  · intro hpair σ
    let σ' := (e.symm.trans σ).trans e
    have heq : (e.trans σ').trans e.symm = σ := RelIso.ext fun x ↦ by
      change e.symm (e (σ (e.symm (e x)))) = σ x
      rw [e.symm_apply_apply, e.symm_apply_apply]
    obtain ⟨φ, ψ, hσ'⟩ := hpair σ'
    rw [G.mem_canonicalDoubleCoverAut_iff]
    rcases aut_completeGraph_fin_two ψ with rfl | rfl
    · refine ⟨φ, Or.inl ?_⟩
      rw [← heq, hσ']
      exact (conj_bipartiteDoubleCoverIso_pair G φ false).2
    · refine ⟨φ, Or.inr ?_⟩
      rw [← heq, hσ']
      exact (conj_bipartiteDoubleCoverIso_pair G φ true).2

end ProductStability

/-! ### 2. Double-Cover R-Thick Criteria and Necessary Conditions for Pair Stability -/

section NecessaryConditions

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `(g₁, g₂)` is a nontrivial double-cover pair automorphism with `g₁ = 1` or `g₂ = 1`, then `G`
is not twin-free. -/
theorem IsDoubleCoverPairAut.not_isTwinFree_of_eq_one {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (hne : g₁ ≠ g₂) (h1 : g₁ = 1 ∨ g₂ = 1) :
    ¬ G.IsTwinFree := fun htf ↦ by
  rcases h1 with rfl | rfl
  · exact hne ((h.eq_one_iff_of_isTwinFree htf).mp rfl).symm
  · exact hne ((h.eq_one_iff_of_isTwinFree htf).mpr rfl)

/-- If `(g₁, g₂)` is a nontrivial double-cover pair automorphism with `g₁ ∈ Aut(G)` or
`g₂ ∈ Aut(G)`, then `G` is not twin-free. -/
theorem IsDoubleCoverPairAut.not_isTwinFree_of_exists_iso {g₁ g₂ : Equiv.Perm V}
    (h : G.IsDoubleCoverPairAut g₁ g₂) (hne : g₁ ≠ g₂)
    (haut : (∃ ψ : G ≃g G, ψ.toEquiv = g₁) ∨ (∃ ψ : G ≃g G, ψ.toEquiv = g₂)) :
    ¬ G.IsTwinFree := by
  rcases haut with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
  · have hdiag : G.IsDoubleCoverPairAut ψ.toEquiv⁻¹ ψ.toEquiv⁻¹ :=
      (isDoubleCoverPairAut_of_iso ψ).inv
    have hcomp : G.IsDoubleCoverPairAut 1 (g₂ * ψ.toEquiv⁻¹) := by
      simpa using h.mul hdiag
    have hne' : (1 : Equiv.Perm V) ≠ g₂ * ψ.toEquiv⁻¹ := fun heq ↦
      hne (mul_inv_eq_one.mp heq.symm).symm
    exact hcomp.not_isTwinFree_of_eq_one hne' (Or.inl rfl)
  · have hdiag : G.IsDoubleCoverPairAut ψ.toEquiv⁻¹ ψ.toEquiv⁻¹ :=
      (isDoubleCoverPairAut_of_iso ψ).inv
    have hcomp : G.IsDoubleCoverPairAut (g₁ * ψ.toEquiv⁻¹) 1 := by
      simpa using h.mul hdiag
    have hne' : g₁ * ψ.toEquiv⁻¹ ≠ (1 : Equiv.Perm V) := fun heq ↦
      hne (mul_inv_eq_one.mp heq)
    exact hcomp.not_isTwinFree_of_eq_one hne' (Or.inr rfl)

/-- Every pair-stable pair of graphs on nonempty vertex types is coprime. -/
theorem areCoprime_of_isPairStable [Nonempty V] [Nonempty W] (hstab : G.IsPairStable H) :
    AreCoprime G H := by
  rw [areCoprime_iff]
  rintro ⟨D, V₁, W₁, hD, Δ, G₁, H₁, ⟨eG⟩, ⟨eH⟩⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨u₁⟩ : Nonempty V₁ := ⟨(eG v₀).1⟩
  obtain ⟨u₂⟩ : Nonempty W₁ := ⟨(eH w₀).1⟩
  obtain ⟨d₁, d₂, hdne⟩ := hD
  let swapProd : (G₁.tensorProd Δ).tensorProd (H₁.tensorProd Δ) ≃sg
      (G₁.tensorProd Δ).tensorProd (H₁.tensorProd Δ) :=
    { toEquiv :=
        { toFun := fun ((a, x), (b, y)) ↦ ((a, y), (b, x))
          invFun := fun ((a, x), (b, y)) ↦ ((a, y), (b, x))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      map_rel_iff' := by
        rintro ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ ⟨⟨a₂, x₂⟩, ⟨b₂, y₂⟩⟩
        simp only [SymmGraph.tensorProd_adj]
        tauto }
  let eGH : ofSimpleGraph (G.tensorProd H) ≃sg
      (G₁.tensorProd Δ).tensorProd (H₁.tensorProd Δ) :=
    SymmGraph.tensorProdCongr eG eH
  let σ : G.tensorProd H ≃g G.tensorProd H :=
    { toEquiv := (eGH.toEquiv.trans swapProd.toEquiv).trans eGH.toEquiv.symm
      map_rel_iff' := fun {p q} ↦ by
        have h1 := eGH.symm.map_rel_iff (a := swapProd (eGH p)) (b := swapProd (eGH q))
        have h2 := swapProd.map_rel_iff (a := eGH p) (b := eGH q)
        have h3 := eGH.map_rel_iff (a := p) (b := q)
        exact h1.trans (h2.trans h3) }
  obtain ⟨φ, ψ, hσ⟩ := isPairStable_iff.mp hstab σ
  let p₁ : V × W := (eG.symm (u₁, d₁), eH.symm (u₂, d₁))
  let p₂ : V × W := (eG.symm (u₁, d₁), eH.symm (u₂, d₂))
  have h1 := congrArg Prod.fst (DFunLike.congr_fun hσ p₁)
  have h2 := congrArg Prod.fst (DFunLike.congr_fun hσ p₂)
  have heGH1 : eGH p₁ = ((u₁, d₁), (u₂, d₁)) :=
    Prod.ext (eG.apply_symm_apply _) (eH.apply_symm_apply _)
  have heGH2 : eGH p₂ = ((u₁, d₁), (u₂, d₂)) :=
    Prod.ext (eG.apply_symm_apply _) (eH.apply_symm_apply _)
  have hval₁ : (σ p₁).1 = eG.symm (u₁, d₁) := by
    change (eGH.symm (swapProd (eGH p₁))).1 = eG.symm (u₁, d₁)
    rw [heGH1]; rfl
  have hval₂ : (σ p₂).1 = eG.symm (u₁, d₂) := by
    change (eGH.symm (swapProd (eGH p₂))).1 = eG.symm (u₁, d₂)
    rw [heGH2]; rfl
  have hleft : (σ p₁).1 = (σ p₂).1 := by
    rw [h1, h2]; rfl
  rw [hval₁, hval₂] at hleft
  exact hdne (congrArg Prod.snd (eG.symm.injective hleft))

/-- In any pair-stable pair `(G, H)` where `W` has at least two vertices, `G` must be twin-free.
-/
theorem isTwinFree_left_of_isPairStable [Nontrivial W] (hstab : G.IsPairStable H) :
    G.IsTwinFree := by
  classical
  rw [isTwinFree_iff]
  intro u₁ u₂ huN
  by_contra hne
  obtain ⟨w₀, w₁, hwne⟩ := exists_pair_ne W
  let f : V × W → V × W := fun (v, w) ↦
    if w = w₀ then (Equiv.swap u₁ u₂ v, w₀) else (v, w)
  have hinv : Function.Involutive f := fun ⟨v, w⟩ ↦ by
    by_cases hw : w = w₀ <;> simp [f, hw]
  have hN12 : ∀ z : V, G.Adj u₁ z ↔ G.Adj u₂ z := fun z ↦ by
    simpa [mem_neighborSet] using Set.ext_iff.mp huN z
  have hsw : ∀ v z : V, G.Adj (Equiv.swap u₁ u₂ v) z ↔ G.Adj v z := fun v z ↦ by
    by_cases hv1 : v = u₁
    · subst hv1; simp [hN12]
    · by_cases hv2 : v = u₂
      · subst hv2; simp [hN12]
      · simp [Equiv.swap_apply_of_ne_of_ne hv1 hv2]
  let σ : G.tensorProd H ≃g G.tensorProd H :=
    { toEquiv := ⟨f, f, hinv, hinv⟩
      map_rel_iff' := by
        rintro ⟨v₁, y₁⟩ ⟨v₂, y₂⟩
        change G.Adj (f (v₁, y₁)).1 (f (v₂, y₂)).1 ∧ H.Adj (f (v₁, y₁)).2 (f (v₂, y₂)).2 ↔
          G.Adj v₁ v₂ ∧ H.Adj y₁ y₂
        by_cases hy1 : y₁ = w₀ <;> by_cases hy2 : y₂ = w₀
        · subst hy1; subst hy2
          exact ⟨fun h ↦ by simpa [f] using h.2, fun h ↦ absurd h.2 H.irrefl⟩
        · simp only [f, hy1, ↓reduceIte, hy2]
          exact and_congr_left fun _ ↦ hsw v₁ v₂
        · simp only [f, hy1, ↓reduceIte, hy2]
          exact and_congr_left fun _ ↦ by
            simpa only [adj_comm G] using hsw v₂ v₁
        · simp only [f, hy1, ↓reduceIte, hy2] }
  obtain ⟨φ, ψ, hσ⟩ := isPairStable_iff.mp hstab σ
  have hf0 : φ u₁ = u₂ := by
    have h := congrArg Prod.fst (DFunLike.congr_fun hσ (u₁, w₀))
    simpa [σ, f] using h.symm
  have hf1 : φ u₁ = u₁ := by
    have h := congrArg Prod.fst (DFunLike.congr_fun hσ (u₁, w₁))
    simpa [σ, f, hwne.symm] using h.symm
  exact hne (hf1.symm.trans hf0)

/-- In any pair-stable pair `(G, H)` where `V` has at least two vertices, `H` must be twin-free.
-/
theorem isTwinFree_right_of_isPairStable [Nontrivial V] (hstab : G.IsPairStable H) :
    H.IsTwinFree :=
  isTwinFree_left_of_isPairStable ((isPairStable_comm G H).mp hstab)

private lemma nontrivial_verts_of_nontrivial_aut {X : Type*} {K : SimpleGraph X}
    (hK : Nontrivial (K ≃g K)) : Nontrivial X := by
  obtain ⟨φ₁, φ₂, hne⟩ := hK
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  exact hne (RelIso.ext fun x ↦ Subsingleton.elim _ _)

private theorem connected_left_of_isPairStable [Nonempty V] (hstab : G.IsPairStable H)
    (hH : Nontrivial (H ≃g H)) : G.Connected := by
  classical
  obtain ⟨ψ₁, ψ₂, hψne⟩ := hH
  let ψ₀ : H ≃g H := ψ₁⁻¹ * ψ₂
  have hψ0 : ψ₀ ≠ 1 := fun heq ↦ hψne (by rw [← mul_one ψ₁, ← heq, mul_inv_cancel_left])
  obtain ⟨w₀, hw₀⟩ : ∃ w : W, ψ₀ w ≠ w := by
    by_contra hall; push Not at hall
    exact hψ0 (RelIso.ext hall)
  have hGpre : G.Preconnected := by
    by_contra hnp
    rw [Preconnected] at hnp; push Not at hnp
    obtain ⟨u₀, u₁, hnr⟩ := hnp
    let C : Set V := {v | G.Reachable u₀ v}
    have hC_adj : ∀ {a b : V}, G.Adj a b → (a ∈ C ↔ b ∈ C) := fun hadj ↦
      ⟨fun ha ↦ ha.trans hadj.reachable, fun hb ↦ hb.trans hadj.symm.reachable⟩
    let toF : V × W → V × W := fun (v, w) ↦ if v ∈ C then (v, ψ₀ w) else (v, w)
    let invF : V × W → V × W := fun (v, w) ↦ if v ∈ C then (v, ψ₀.symm w) else (v, w)
    have hinv : Function.LeftInverse invF toF ∧ Function.RightInverse invF toF :=
      ⟨fun (v, w) ↦ by by_cases hv : v ∈ C <;> simp [toF, invF, hv],
       fun (v, w) ↦ by by_cases hv : v ∈ C <;> simp [toF, invF, hv]⟩
    let σ : G.tensorProd H ≃g G.tensorProd H :=
      { toEquiv := ⟨toF, invF, hinv.1, hinv.2⟩
        map_rel_iff' := by
          rintro ⟨a, x⟩ ⟨b, y⟩
          change G.Adj (toF (a, x)).1 (toF (b, y)).1 ∧ H.Adj (toF (a, x)).2 (toF (b, y)).2 ↔
            G.Adj a b ∧ H.Adj x y
          by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;>
            simp only [toF, ha, hb, ↓reduceIte]
          · exact and_congr_right fun _ ↦ ψ₀.map_rel_iff
          · exact ⟨fun h ↦ absurd ((hC_adj h.1).mp ha) hb,
              fun h ↦ absurd ((hC_adj h.1).mp ha) hb⟩
          · exact ⟨fun h ↦ absurd ((hC_adj h.1).mpr hb) ha,
              fun h ↦ absurd ((hC_adj h.1).mpr hb) ha⟩ }
    obtain ⟨φ, ψ, hσ⟩ := isPairStable_iff.mp hstab σ
    have h0 : ψ w₀ = ψ₀ w₀ := by
      have hu0 : u₀ ∈ C := Reachable.refl u₀
      have h := congrArg Prod.snd (DFunLike.congr_fun hσ (u₀, w₀))
      simpa [σ, toF, hu0] using h.symm
    have h1 : ψ w₀ = w₀ := by
      have hu1 : u₁ ∉ C := hnr
      have h := congrArg Prod.snd (DFunLike.congr_fun hσ (u₁, w₀))
      simpa [σ, toF, hu1] using h.symm
    exact hw₀ (h0.symm.trans h1)
  exact ⟨hGpre⟩

/-- If `(G, H)` is pair-stable and both `Aut(G)` and `Aut(H)` are nontrivial, then both `G` and
`H` are connected. -/
theorem connected_of_isPairStable (hstab : G.IsPairStable H)
    (hG : Nontrivial (G ≃g G)) (hH : Nontrivial (H ≃g H)) :
    G.Connected ∧ H.Connected :=
  let _ : Nonempty V := nontrivial_verts_of_nontrivial_aut hG |>.to_nonempty
  let _ : Nonempty W := nontrivial_verts_of_nontrivial_aut hH |>.to_nonempty
  ⟨connected_left_of_isPairStable hstab hH,
    connected_left_of_isPairStable ((isPairStable_comm G H).mp hstab) hG⟩

private lemma hasNoIsolated_of_connected_nontrivial {X : Type*} [Nontrivial X]
    {K : SimpleGraph X} (hK : K.Connected) (x : X) : ∃ y : X, K.Adj x y := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hz : ∃ z, z ≠ x := by
    by_cases hax : a = x
    · exact ⟨b, hax ▸ hab.symm⟩
    · exact ⟨a, hax⟩
  obtain ⟨z, hzx⟩ := hz
  obtain ⟨p⟩ := hK.preconnected x z
  cases p with
  | nil => exact absurd rfl hzx
  | @cons _ y _ hadj _ => exact ⟨y, hadj⟩

private lemma exists_coloring_eq_and_ne {Y : Type*} (cY : Y → Bool)
    {y₀ y₁ : Y} (hy : cY y₀ ≠ cY y₁) (b : Bool) :
    (∃ y : Y, b = cY y) ∧ (∃ y' : Y, b ≠ cY y') := by
  refine ⟨?_, ?_⟩ <;> [by_cases h : b = cY y₀; by_cases h : b ≠ cY y₀]
  · exact ⟨y₀, h⟩
  · refine ⟨y₁, ?_⟩; cases b <;> cases hy0 : cY y₀ <;> cases hy1 : cY y₁ <;> simp_all
  · exact ⟨y₀, h⟩
  · refine ⟨y₁, ?_⟩; cases b <;> cases hy0 : cY y₀ <;> cases hy1 : cY y₁ <;> simp_all

private def mkBipartitePieceIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (cG : G.Coloring Bool) (cH : H.Coloring Bool)
    (α : G ≃g G) (β : H ≃g H)
    (hpres : ∀ x : V × W, (cG (α x.1) = cH (β x.2)) ↔ (cG x.1 = cH x.2)) :
    G.tensorProd H ≃g G.tensorProd H where
  toEquiv :=
    { toFun := fun (u, w) ↦ if cG u = cH w then (α u, β w) else (u, w)
      invFun := fun (u, w) ↦ if cG u = cH w then (α.symm u, β.symm w) else (u, w)
      left_inv := fun (u, w) ↦ by
        by_cases h : cG u = cH w
        · have h' : cG (α u) = cH (β w) := (hpres (u, w)).mpr h
          simp [h, h']
        · simp [h]
      right_inv := fun (u, w) ↦ by
        by_cases h : cG u = cH w
        · have h' : cG (α.symm u) = cH (β.symm w) :=
            (hpres (α.symm u, β.symm w)).mp (by simpa using h)
          simp [h, h']
        · simp [h] }
  map_rel_iff' := by
    rintro ⟨a, x⟩ ⟨b, y⟩
    have hstep_pres : ∀ {u v : V} {s t : W}, G.Adj u v → H.Adj s t →
        (cG u = cH s ↔ cG v = cH t) := fun {u v s t} huv hst ↦ by
      have hu : cG u ≠ cG v := cG.valid huv
      have hs : cH s ≠ cH t := cH.valid hst
      cases hcu : cG u <;> cases hcs : cH s <;> cases hcv : cG v <;> cases hct : cH t <;> simp_all
    by_cases hax : cG a = cH x <;> by_cases hby : cG b = cH y <;>
      simp only [tensorProd_adj, Equiv.coe_fn_mk, hax, hby, ↓reduceIte]
    · exact and_congr α.map_rel_iff β.map_rel_iff
    · exact ⟨fun h ↦ absurd ((hstep_pres h.1 h.2).mp ((hpres (a, x)).mpr hax)) hby,
        fun h ↦ absurd ((hstep_pres h.1 h.2).mp hax) hby⟩
    · exact ⟨fun h ↦ absurd ((hstep_pres h.1 h.2).mpr ((hpres (b, y)).mpr hby)) hax,
        fun h ↦ absurd ((hstep_pres h.1 h.2).mpr hby) hax⟩

/-- If `(G, H)` is pair-stable and both `Aut(G)` and `Aut(H)` are nontrivial, then at least one
of `G` or `H` is non-bipartite. -/
theorem not_isBipartite_of_isPairStable (hstab : G.IsPairStable H)
    (hG : Nontrivial (G ≃g G)) (hH : Nontrivial (H ≃g H)) :
    ¬ G.IsBipartite ∨ ¬ H.IsBipartite := by
  by_contra hboth; push Not at hboth
  obtain ⟨⟨cG'⟩, ⟨cH'⟩⟩ := hboth
  let cG : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv cG'
  let cH : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv cH'
  obtain ⟨hGc, hHc⟩ := connected_of_isPairStable hstab hG hH
  have _ : Nontrivial V := nontrivial_verts_of_nontrivial_aut hG
  have _ : Nontrivial W := nontrivial_verts_of_nontrivial_aut hH
  obtain ⟨u₀⟩ := hGc.nonempty
  obtain ⟨w₀⟩ := hHc.nonempty
  obtain ⟨u₁, hu₁⟩ := hasNoIsolated_of_connected_nontrivial hGc u₀
  obtain ⟨w₁, hw₁⟩ := hasNoIsolated_of_connected_nontrivial hHc w₀
  have hcG_ne : cG u₀ ≠ cG u₁ := cG.valid hu₁
  have hcH_ne : cH w₀ ≠ cH w₁ := cH.valid hw₁
  obtain ⟨φ₁, φ₂, hφne⟩ := hG
  let φ₀ : G ≃g G := φ₁⁻¹ * φ₂
  have hφ0 : φ₀ ≠ 1 := fun heq ↦ hφne (by rw [← mul_one φ₁, ← heq, mul_inv_cancel_left])
  obtain ⟨ψ₁, ψ₂, hψne⟩ := hH
  let ψ₀ : H ≃g H := ψ₁⁻¹ * ψ₂
  have hψ0 : ψ₀ ≠ 1 := fun heq ↦ hψne (by rw [← mul_one ψ₁, ← heq, mul_inv_cancel_left])
  rcases Coloring.eq_or_eq_recolorOfEquiv_boolNot hGc.preconnected cG (cG.comp φ₀.toHom) with
    hφfix | hφswap
  · obtain ⟨v, hv⟩ : ∃ v : V, φ₀ v ≠ v := by
      by_contra hall; push Not at hall; exact hφ0 (RelIso.ext hall)
    have hpres : ∀ x : V × W, (cG (φ₀ x.1) = cH x.2) ↔ (cG x.1 = cH x.2) := fun ⟨a, b⟩ ↦ by
      have h : cG (φ₀ a) = cG a := DFunLike.congr_fun hφfix a
      rw [h]
    obtain ⟨φ, _, hσ⟩ := isPairStable_iff.mp hstab (mkBipartitePieceIso cG cH φ₀ 1 hpres)
    obtain ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩ := exists_coloring_eq_and_ne cH hcH_ne (cG v)
    have ha : φ₀ v = φ v := by
      have h := congrArg Prod.fst (DFunLike.congr_fun hσ (v, w))
      simpa [mkBipartitePieceIso, hw] using h
    have hb : v = φ v := by
      have h := congrArg Prod.fst (DFunLike.congr_fun hσ (v, w'))
      simpa [mkBipartitePieceIso, hw'] using h
    exact hv (ha.trans hb.symm)
  · rcases Coloring.eq_or_eq_recolorOfEquiv_boolNot hHc.preconnected cH (cH.comp ψ₀.toHom) with
      hψfix | hψswap
    · obtain ⟨w, hw⟩ : ∃ w : W, ψ₀ w ≠ w := by
        by_contra hall; push Not at hall; exact hψ0 (RelIso.ext hall)
      have hpres : ∀ x : V × W, (cG x.1 = cH (ψ₀ x.2)) ↔ (cG x.1 = cH x.2) := fun ⟨a, b⟩ ↦ by
        have h : cH (ψ₀ b) = cH b := DFunLike.congr_fun hψfix b
        rw [h]
      obtain ⟨_, ψ, hσ⟩ := isPairStable_iff.mp hstab (mkBipartitePieceIso cG cH 1 ψ₀ hpres)
      obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := exists_coloring_eq_and_ne cG hcG_ne (cH w)
      have ha : ψ₀ w = ψ w := by
        have h := congrArg Prod.snd (DFunLike.congr_fun hσ (v, w))
        simpa [mkBipartitePieceIso, hv.symm] using h
      have hb : w = ψ w := by
        have h := congrArg Prod.snd (DFunLike.congr_fun hσ (v', w))
        simpa [mkBipartitePieceIso, hv'.symm] using h
      exact hw (ha.trans hb.symm)
    · have hpres : ∀ x : V × W, (cG (φ₀ x.1) = cH (ψ₀ x.2)) ↔ (cG x.1 = cH x.2) := fun ⟨a, b⟩ ↦ by
        have ha : cG (φ₀ a) = !(cG a) := DFunLike.congr_fun hφswap a
        have hb : cH (ψ₀ b) = !(cH b) := DFunLike.congr_fun hψswap b
        rw [ha, hb]; cases hcga : cG a <;> cases hchb : cH b <;> simp
      obtain ⟨φ, _, hσ⟩ := isPairStable_iff.mp hstab (mkBipartitePieceIso cG cH φ₀ ψ₀ hpres)
      have hφ_ne : ∀ a : V, φ₀ a ≠ a := fun a heq ↦ by
        have ha : cG (φ₀ a) = !(cG a) := DFunLike.congr_fun hφswap a
        rw [heq] at ha; cases h : cG a <;> simp [h] at ha
      obtain ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩ := exists_coloring_eq_and_ne cH hcH_ne (cG u₀)
      have ha : φ₀ u₀ = φ u₀ := by
        have h := congrArg Prod.fst (DFunLike.congr_fun hσ (u₀, w))
        simpa [mkBipartitePieceIso, hw] using h
      have hb : u₀ = φ u₀ := by
        have h := congrArg Prod.fst (DFunLike.congr_fun hσ (u₀, w'))
        simpa [mkBipartitePieceIso, hw'] using h
      exact hφ_ne u₀ (ha.trans hb.symm)

end NecessaryConditions

/-! ### 3. Nontrivial and Trivial Instability Taxonomy -/

section InstabilityTaxonomy

variable {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {H : SimpleGraph W} {H' : SimpleGraph W'}

private lemma iso_isBipartite_iff {A B : Type*} {X : SimpleGraph A} {Y : SimpleGraph B}
    (e : X ≃g Y) : X.IsBipartite ↔ Y.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

/-- A graph pair `(G, H)` is *nontrivially unstable* if it is unstable, both `G` and `H` are
connected, coprime, and twin-free, and at least one of them is non-bipartite. -/
def IsNontriviallyUnstable (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ G.IsPairStable H ∧ G.Connected ∧ H.Connected ∧ AreCoprime G H ∧
    G.IsTwinFree ∧ H.IsTwinFree ∧ (¬ G.IsBipartite ∨ ¬ H.IsBipartite)

/-- Definitional unfolding of `SimpleGraph.IsNontriviallyUnstable`. -/
lemma isNontriviallyUnstable_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsNontriviallyUnstable H =
      (¬ G.IsPairStable H ∧ G.Connected ∧ H.Connected ∧ AreCoprime G H ∧
        G.IsTwinFree ∧ H.IsTwinFree ∧ (¬ G.IsBipartite ∨ ¬ H.IsBipartite)) := rfl

/-- Characterization of `SimpleGraph.IsNontriviallyUnstable`. -/
@[grind =]
theorem isNontriviallyUnstable_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsNontriviallyUnstable H ↔
      ¬ G.IsPairStable H ∧ G.Connected ∧ H.Connected ∧ AreCoprime G H ∧
        G.IsTwinFree ∧ H.IsTwinFree ∧ (¬ G.IsBipartite ∨ ¬ H.IsBipartite) := Iff.rfl

/-- A graph pair `(G, H)` is *trivially unstable* if it is unstable and not nontrivially
unstable. -/
def IsTriviallyUnstable (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ¬ G.IsPairStable H ∧ ¬ G.IsNontriviallyUnstable H

/-- Definitional unfolding of `SimpleGraph.IsTriviallyUnstable`. -/
lemma isTriviallyUnstable_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsTriviallyUnstable H = (¬ G.IsPairStable H ∧ ¬ G.IsNontriviallyUnstable H) := rfl

/-- Characterization of `SimpleGraph.IsTriviallyUnstable`. -/
@[grind =]
theorem isTriviallyUnstable_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsTriviallyUnstable H ↔ ¬ G.IsPairStable H ∧ ¬ G.IsNontriviallyUnstable H := Iff.rfl

/-- Symmetry of `SimpleGraph.IsNontriviallyUnstable`. -/
theorem isNontriviallyUnstable_comm (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsNontriviallyUnstable H ↔ H.IsNontriviallyUnstable G := by
  simp only [isNontriviallyUnstable_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨?_, h3, h2, h4.symm, h6, h5, h7.symm⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨?_, h3, h2, h4.symm, h6, h5, h7.symm⟩⟩
  · rwa [isPairStable_comm H G]
  · rwa [isPairStable_comm G H]

/-- Symmetry of `SimpleGraph.IsTriviallyUnstable`. -/
theorem isTriviallyUnstable_comm (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsTriviallyUnstable H ↔ H.IsTriviallyUnstable G := by
  rw [isTriviallyUnstable_iff, isTriviallyUnstable_iff, isPairStable_comm G H,
    isNontriviallyUnstable_comm G H]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsNontriviallyUnstable`. -/
theorem Iso.isNontriviallyUnstable_iff (eG : G ≃g G') (eH : H ≃g H') :
    G.IsNontriviallyUnstable H ↔ G'.IsNontriviallyUnstable H' := by
  rw [SimpleGraph.isNontriviallyUnstable_iff, SimpleGraph.isNontriviallyUnstable_iff,
    eG.isPairStable_iff eH, eG.connected_iff, eH.connected_iff,
    PaperLib.SimpleGraph.Iso.areCoprime_iff eG eH, eG.isTwinFree_iff, eH.isTwinFree_iff,
    iso_isBipartite_iff eG, iso_isBipartite_iff eH]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTriviallyUnstable`. -/
theorem Iso.isTriviallyUnstable_iff (eG : G ≃g G') (eH : H ≃g H') :
    G.IsTriviallyUnstable H ↔ G'.IsTriviallyUnstable H' := by
  rw [SimpleGraph.isTriviallyUnstable_iff, SimpleGraph.isTriviallyUnstable_iff,
    eG.isPairStable_iff eH, eG.isNontriviallyUnstable_iff eH]

/-- A single graph `G` is *nontrivially unstable* if it is unstable, connected, twin-free, and
non-bipartite. -/
def IsGraphNontriviallyUnstable (G : SimpleGraph V) : Prop :=
  ¬ G.IsStable ∧ G.Connected ∧ G.IsTwinFree ∧ ¬ G.IsBipartite

/-- Definitional unfolding of `SimpleGraph.IsGraphNontriviallyUnstable`. -/
lemma isGraphNontriviallyUnstable_def (G : SimpleGraph V) :
    G.IsGraphNontriviallyUnstable =
      (¬ G.IsStable ∧ G.Connected ∧ G.IsTwinFree ∧ ¬ G.IsBipartite) := rfl

/-- Characterization of `SimpleGraph.IsGraphNontriviallyUnstable`. -/
@[grind =]
theorem isGraphNontriviallyUnstable_iff {G : SimpleGraph V} :
    G.IsGraphNontriviallyUnstable ↔
      ¬ G.IsStable ∧ G.Connected ∧ G.IsTwinFree ∧ ¬ G.IsBipartite := Iff.rfl

/-- A single graph `G` is *trivially unstable* if it is unstable and not nontrivially unstable. -/
def IsGraphTriviallyUnstable (G : SimpleGraph V) : Prop :=
  ¬ G.IsStable ∧ ¬ G.IsGraphNontriviallyUnstable

/-- Definitional unfolding of `SimpleGraph.IsGraphTriviallyUnstable`. -/
lemma isGraphTriviallyUnstable_def (G : SimpleGraph V) :
    G.IsGraphTriviallyUnstable = (¬ G.IsStable ∧ ¬ G.IsGraphNontriviallyUnstable) := rfl

/-- Characterization of `SimpleGraph.IsGraphTriviallyUnstable`. -/
@[grind =]
theorem isGraphTriviallyUnstable_iff {G : SimpleGraph V} :
    G.IsGraphTriviallyUnstable ↔ ¬ G.IsStable ∧ ¬ G.IsGraphNontriviallyUnstable := Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsGraphNontriviallyUnstable`. -/
theorem Iso.isGraphNontriviallyUnstable_iff (e : G ≃g G') :
    G.IsGraphNontriviallyUnstable ↔ G'.IsGraphNontriviallyUnstable := by
  rw [SimpleGraph.isGraphNontriviallyUnstable_iff, SimpleGraph.isGraphNontriviallyUnstable_iff,
    e.isStable_iff, e.connected_iff, e.isTwinFree_iff, iso_isBipartite_iff e]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsGraphTriviallyUnstable`. -/
theorem Iso.isGraphTriviallyUnstable_iff (e : G ≃g G') :
    G.IsGraphTriviallyUnstable ↔ G'.IsGraphTriviallyUnstable := by
  rw [SimpleGraph.isGraphTriviallyUnstable_iff, SimpleGraph.isGraphTriviallyUnstable_iff,
    e.isStable_iff, e.isGraphNontriviallyUnstable_iff]

/-- Consistency of single-graph and pair nontrivial instability: `(G, K_2)` is nontrivially
unstable if and only if `G` is nontrivially unstable. -/
theorem isNontriviallyUnstable_completeGraph_fin_two_iff (G : SimpleGraph V) :
    G.IsNontriviallyUnstable (completeGraph (Fin 2)) ↔ G.IsGraphNontriviallyUnstable := by
  have hK2c : (completeGraph (Fin 2)).Connected :=
    connected_iff _ |>.mpr ⟨fun u v ↦ by
      fin_cases u <;> fin_cases v
      · exact .refl 0
      · exact Adj.reachable Fin.zero_ne_one
      · exact Adj.reachable Fin.zero_ne_one.symm
      · exact .refl 1, ⟨0⟩⟩
  have hK2tf : (completeGraph (Fin 2)).IsTwinFree := isTwinFree_completeGraph (Fin 2)
  have hK2b : (completeGraph (Fin 2)).IsBipartite := ⟨Coloring.mk id fun h ↦ h⟩
  simp only [isNontriviallyUnstable_iff, isGraphNontriviallyUnstable_iff,
    ← isStable_iff_isPairStable_completeGraph_fin_two]
  refine ⟨fun ⟨h1, h2, _, _, h5, _, h7⟩ ↦ ⟨h1, h2, h5, h7.resolve_right (not_not.mpr hK2b)⟩,
    fun ⟨h1, h2, h5, h7⟩ ↦ ⟨h1, h2, hK2c,
      areCoprime_of_not_isBipartite_completeGraph_fin_two h7, h5, hK2tf, Or.inl h7⟩⟩

/-- Consistency of single-graph and pair trivial instability for `H = K_2`. -/
theorem isTriviallyUnstable_completeGraph_fin_two_iff (G : SimpleGraph V) :
    G.IsTriviallyUnstable (completeGraph (Fin 2)) ↔ G.IsGraphTriviallyUnstable := by
  rw [isTriviallyUnstable_iff, isGraphTriviallyUnstable_iff,
    isStable_iff_isPairStable_completeGraph_fin_two,
    isNontriviallyUnstable_completeGraph_fin_two_iff]

end InstabilityTaxonomy

/-! ### 4. Sharpness Witnesses for Errata -/

section SharpnessWitnesses

/-- Sharpness witness for `isTwinFree_right_of_isPairStable`: the pair
`(⊥ : SimpleGraph (Fin 1), ⊥ : SimpleGraph (Fin 2))` is pair-stable even though the second factor
is not twin-free (`Nontrivial (Fin 1)` fails). -/
theorem isPairStable_bot_fin_one_bot_fin_two :
    (⊥ : SimpleGraph (Fin 1)).IsPairStable (⊥ : SimpleGraph (Fin 2)) ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).IsTwinFree := by
  refine ⟨?_, fun htf ↦ absurd (htf (by ext x; simp)) Fin.zero_ne_one⟩
  rw [isPairStable_iff]
  intro σ
  let f : Equiv.Perm (Fin 2) :=
    { toFun := fun i ↦ (σ (0, i)).2
      invFun := fun j ↦ (σ.symm (0, j)).2
      left_inv := fun i ↦ by
        have hp : (0, (σ (0, i)).2) = σ (0, i) := Prod.ext (Subsingleton.elim _ _) rfl
        dsimp only
        rw [hp]
        exact congrArg Prod.snd (σ.symm_apply_apply (0, i))
      right_inv := fun j ↦ by
        have hp : (0, (σ.symm (0, j)).2) = σ.symm (0, j) := Prod.ext (Subsingleton.elim _ _) rfl
        dsimp only
        rw [hp]
        exact congrArg Prod.snd (σ.apply_symm_apply (0, j)) }
  let ψ : (⊥ : SimpleGraph (Fin 2)) ≃g (⊥ : SimpleGraph (Fin 2)) :=
    { toEquiv := f
      map_rel_iff' := by simp }
  refine ⟨1, ψ, RelIso.ext fun ⟨a, b⟩ ↦ ?_⟩
  have ha : a = 0 := Subsingleton.elim _ _
  subst ha
  exact Prod.ext (Subsingleton.elim _ _) rfl

/-- Sharpness witness on bipartite graphs: every double-cover pair automorphism `(g₁, g₂)` of
`K_2 = completeGraph (Fin 2)` satisfies `g₁ = g₂` even though `K_2` is unstable. -/
theorem forall_eq_of_isDoubleCoverPairAut_completeGraph_fin_two
    {g₁ g₂ : Equiv.Perm (Fin 2)} (h : (completeGraph (Fin 2)).IsDoubleCoverPairAut g₁ g₂) :
    g₁ = g₂ :=
  Equiv.ext fun u ↦ by_contra fun hne ↦ (completeGraph (Fin 2)).irrefl ((h u u).mp hne)

end SharpnessWitnesses

end SimpleGraph
