/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.PairStability.BoxProductRefinement
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Algebra.Order.Group.End

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Cartesian Prime Graphs and Automorphism Groups of Finite Box Products

This module develops Cartesian primality (`SimpleGraph.IsCartesianPrime`) and proves Sabidussi's /
Hammack–Imrich–Klavžar's automorphism theorem for finite Cartesian box products of connected prime
simple graphs (`SimpleGraph.piBoxProdAutMulEquivDisjointUnionAut`):

1. **Cartesian prime graphs (`SimpleGraph.IsCartesianPrime`)**:
   - Definition on `G : SimpleGraph V` (`Nontrivial V` and any decomposition `G ≃g GA □ GB` forces
     `Subsingleton A ∨ Subsingleton B`), universe-polymorphic elimination
     `SimpleGraph.IsCartesianPrime.subsingleton_or_subsingleton`, isomorphism invariance
     `SimpleGraph.Iso.isCartesianPrime_iff`, complete-graph primality
     `SimpleGraph.isCartesianPrime_top`, and non-primality witness on `C₄`
     (`SimpleGraph.not_isCartesianPrime_cycleGraph_four`).
2. **Coordinate splitting and common-refinement dichotomy**:
   - `SimpleGraph.piBoxProdSplitIso` isolating coordinate `i` of `SimpleGraph.piBoxProd G` as
     `G i □ SimpleGraph.piBoxProd (fun j : {j // j ≠ i} ↦ G j.1)`.
   - `SimpleGraph.disjointUnionAutToPiBoxProdAutHom`: for any indexed family of connected graphs
     `G : ∀ i : ι, SimpleGraph (V i)`, every automorphism of `SimpleGraph.disjointUnion G` induces
     an automorphism of `SimpleGraph.piBoxProd G`.
3. **Automorphism group isomorphism (`SimpleGraph.piBoxProdAutMulEquivDisjointUnionAut`)**:
   - When `[Finite ι]` and every `G i` is connected and Cartesian prime, every automorphism of
     `SimpleGraph.piBoxProd G` arises uniquely from an automorphism of
     `SimpleGraph.disjointUnion G`, giving `(SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G) ≃*
     (SimpleGraph.disjointUnion G ≃g SimpleGraph.disjointUnion G)`.
   - Binary corollary `SimpleGraph.boxProdAutMulEquivProdAut` for two non-isomorphic connected
     Cartesian prime graphs (`(G □ H ≃g G □ H) ≃* (G ≃g G) × (H ≃g H)`), plus `[Nontrivial]`
     witnesses.

## Main declarations

- `SimpleGraph.IsCartesianPrime`, `SimpleGraph.isCartesianPrime_def`,
  `SimpleGraph.isCartesianPrime_iff`, `SimpleGraph.IsCartesianPrime.nontrivial`,
  `SimpleGraph.IsCartesianPrime.subsingleton_or_subsingleton`,
  `SimpleGraph.Iso.isCartesianPrime_iff`, `SimpleGraph.isCartesianPrime_top`,
  `SimpleGraph.not_isCartesianPrime_cycleGraph_four`.
- `SimpleGraph.piBoxProdSplitIso`, `SimpleGraph.disjointUnionIndexPerm`,
  `SimpleGraph.disjointUnionAutToPiBoxProdAutHom`.
- `SimpleGraph.disjointUnionAutToPiBoxProdAutHom_bijective`,
  `SimpleGraph.piBoxProdAutMulEquivDisjointUnionAut`,
  `SimpleGraph.boxProdAutMulEquivProdAut`.
-/

public section

open Function

namespace SimpleGraph

universe u v w

/-! ### 1. Cartesian Prime Simple Graphs -/

section CartesianPrime

/-- A simple graph `G : SimpleGraph V` (`V : Type u`) is **Cartesian prime** (indecomposable under
the Cartesian box product `□`) if `V` is nontrivial (`|V| ≥ 2`) and every Cartesian decomposition
`G ≃g GA □ GB` has a subsingleton factor. -/
def IsCartesianPrime {V : Type u} (G : SimpleGraph V) : Prop :=
  Nontrivial V ∧ ∀ {A B : Type u} (GA : SimpleGraph A) (GB : SimpleGraph B),
    Nonempty (G ≃g GA □ GB) → Subsingleton A ∨ Subsingleton B

/-- Definitional unfolding of `SimpleGraph.IsCartesianPrime`. -/
lemma isCartesianPrime_def {V : Type u} (G : SimpleGraph V) :
    G.IsCartesianPrime =
      (Nontrivial V ∧ ∀ {A B : Type u} (GA : SimpleGraph A) (GB : SimpleGraph B),
        Nonempty (G ≃g GA □ GB) → Subsingleton A ∨ Subsingleton B) := by
  rfl

/-- Logical characterization of `SimpleGraph.IsCartesianPrime`. -/
@[simp, grind =]
theorem isCartesianPrime_iff {V : Type u} {G : SimpleGraph V} :
    G.IsCartesianPrime ↔
      Nontrivial V ∧ ∀ {A B : Type u} (GA : SimpleGraph A) (GB : SimpleGraph B),
        Nonempty (G ≃g GA □ GB) → Subsingleton A ∨ Subsingleton B := by
  rfl

/-- Every Cartesian prime graph has a nontrivial vertex type. -/
theorem IsCartesianPrime.nontrivial {V : Type u} {G : SimpleGraph V} (h : G.IsCartesianPrime) :
    Nontrivial V :=
  h.1

/-- Universe-polymorphic elimination for `SimpleGraph.IsCartesianPrime`: if `G : SimpleGraph V` is
Cartesian prime (`V : Type u`), then any decomposition `e : G ≃g GA □ GB` with `A : Type v` and
`B : Type w` in arbitrary universes satisfies `Subsingleton A ∨ Subsingleton B`. -/
theorem IsCartesianPrime.subsingleton_or_subsingleton {V : Type u} {A : Type v} {B : Type w}
    {G : SimpleGraph V} (hG : G.IsCartesianPrime) (GA : SimpleGraph A) (GB : SimpleGraph B)
    (e : G ≃g GA □ GB) : Subsingleton A ∨ Subsingleton B := by
  by_cases hA : Nonempty A
  · by_cases hB : Nonempty B
    · obtain ⟨a₀⟩ := hA
      obtain ⟨b₀⟩ := hB
      let fA : A ↪ V :=
        { toFun := fun a ↦ e.symm (a, b₀)
          inj' := fun a₁ a₂ h ↦ (Prod.mk.inj (e.symm.injective h)).1 }
      let fB : B ↪ V :=
        { toFun := fun b ↦ e.symm (a₀, b)
          inj' := fun b₁ b₂ h ↦ (Prod.mk.inj (e.symm.injective h)).2 }
      let A' : Type u := Set.range fA
      let B' : Type u := Set.range fB
      let eqA : A ≃ A' := Equiv.ofInjective fA fA.injective
      let eqB : B ≃ B' := Equiv.ofInjective fB fB.injective
      let GA' : SimpleGraph A' := GA.comap eqA.symm
      let GB' : SimpleGraph B' := GB.comap eqB.symm
      let isoA : GA ≃g GA' :=
        { toEquiv := eqA
          map_rel_iff' := by
            intro x y
            simp [GA'] }
      let isoB : GB ≃g GB' :=
        { toEquiv := eqB
          map_rel_iff' := by
            intro x y
            simp [GB'] }
      rcases hG.2 GA' GB' ⟨e.trans (Iso.boxProdCongr isoA isoB)⟩ with hsubA' | hsubB'
      · exact Or.inl eqA.subsingleton
      · exact Or.inr eqB.subsingleton
    · rw [not_nonempty_iff] at hB
      exact Or.inr inferInstance
  · rw [not_nonempty_iff] at hA
    exact Or.inl inferInstance

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsCartesianPrime`. -/
theorem Iso.isCartesianPrime_iff {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.IsCartesianPrime ↔ H.IsCartesianPrime := by
  constructor
  · intro hG
    have := hG.1
    refine ⟨φ.toEquiv.symm.nontrivial, fun GA GB ⟨e⟩ ↦ ?_⟩
    exact hG.subsingleton_or_subsingleton GA GB (φ.trans e)
  · intro hH
    have := hH.1
    refine ⟨φ.toEquiv.nontrivial, fun GA GB ⟨e⟩ ↦ ?_⟩
    exact hH.subsingleton_or_subsingleton GA GB (φ.symm.trans e)

/-- Every complete graph `⊤ : SimpleGraph V` on a nontrivial vertex type `[Nontrivial V]` is
Cartesian prime. -/
theorem isCartesianPrime_top {V : Type u} [Nontrivial V] :
    (⊤ : SimpleGraph V).IsCartesianPrime := by
  refine ⟨‹Nontrivial V›, fun GA GB ⟨e⟩ ↦ ?_⟩
  by_contra! hnot
  obtain ⟨hnotA, hnotB⟩ := hnot
  obtain ⟨a₁, a₂, ha⟩ := hnotA
  obtain ⟨b₁, b₂, hb⟩ := hnotB
  have hne : e.symm (a₁, b₁) ≠ e.symm (a₂, b₂) :=
    e.symm.injective.ne fun h ↦ ha (Prod.mk.inj h).1
  have hadj : (GA □ GB).Adj (a₁, b₁) (a₂, b₂) :=
    e.symm.map_rel_iff.mp ((top_adj _ _).mpr hne)
  rw [boxProd_adj] at hadj
  rcases hadj with ⟨_, hb_eq⟩ | ⟨_, ha_eq⟩
  · exact hb hb_eq
  · exact ha ha_eq

/-- Negative witness: the `4`-cycle `cycleGraph 4` is not Cartesian prime, since
`cycleGraph 4 ≃g K₂ □ K₂`. -/
theorem not_isCartesianPrime_cycleGraph_four : ¬ (cycleGraph 4).IsCartesianPrime := by
  intro hprime
  let iso : cycleGraph 4 ≃g (⊤ : SimpleGraph Bool) □ (⊤ : SimpleGraph Bool) :=
    { toEquiv :=
        { toFun := fun i ↦
            match i with
            | 0 => (false, false)
            | 1 => (true, false)
            | 2 => (true, true)
            | 3 => (false, true)
          invFun := fun p ↦
            match p with
            | (false, false) => 0
            | (true, false) => 1
            | (true, true) => 2
            | (false, true) => 3
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl }
      map_rel_iff' := by
        intro i j
        simp only [Equiv.coe_fn_mk, boxProd_adj, top_adj]
        fin_cases i <;> fin_cases j <;> decide }
  rcases hprime.2 (⊤ : SimpleGraph Bool) (⊤ : SimpleGraph Bool) ⟨iso⟩ with hsub | hsub <;>
    exact Bool.noConfusion (Subsingleton.elim false true)

end CartesianPrime

/-! ### 2. Coordinate Splitting and Disjoint-Union-to-Box-Product Automorphism Homomorphism -/

section DisjointUnionToBoxHom

/-- Canonical graph isomorphism `G □ H ≃g G` when `H` has a subsingleton nonempty vertex type. -/
noncomputable def boxProdSubsingletonRightIso {A B : Type*} (GA : SimpleGraph A)
    (GB : SimpleGraph B) (hsub : Subsingleton B) (hne : Nonempty B) : GA □ GB ≃g GA where
  toEquiv :=
    { toFun := Prod.fst
      invFun := fun a ↦ (a, Classical.choice hne)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (hsub.elim _ b)
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Equiv.coe_fn_mk, boxProd_adj, hsub.elim b₁ b₂, and_true]
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨hgb, _⟩)
    · exact h
    · exact False.elim (GB.loopless.irrefl _ hgb)

/-- Splitting coordinate `i : ι` off `SimpleGraph.piBoxProd G` yields a graph isomorphism onto
`(G i) □ SimpleGraph.piBoxProd (fun j : {j : ι // j ≠ i} ↦ G j.1)`. -/
def piBoxProdSplitIso {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    (G : ∀ k : ι, SimpleGraph (V k)) (i : ι) :
    piBoxProd G ≃g (G i) □ piBoxProd (fun j : {j : ι // j ≠ i} ↦ G j.val) where
  toEquiv :=
    { toFun := fun x ↦ (x i, fun j ↦ x j.val)
      invFun := fun p k ↦ if h : k = i then h ▸ p.1 else p.2 ⟨k, h⟩
      left_inv := fun x ↦ funext fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun ⟨u, r⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, boxProd_adj, piBoxProd_adj]
    constructor
    · rintro (⟨hadj_i, hr_eq⟩ | ⟨⟨j, hadj_j, hrest⟩, hxi_eq⟩)
      · refine ⟨i, hadj_i, fun k hk ↦ congrFun hr_eq ⟨k, hk⟩⟩
      · refine ⟨j.val, hadj_j, fun k hk ↦ ?_⟩
        by_cases hki : k = i
        · subst hki; exact hxi_eq
        · exact hrest ⟨k, hki⟩ (fun h ↦ hk (congrArg Subtype.val h))
    · rintro ⟨k, hadj_k, hrest⟩
      by_cases hki : k = i
      · subst hki
        exact Or.inl ⟨hadj_k, funext fun j ↦ hrest j.val j.property⟩
      · exact Or.inr ⟨⟨⟨k, hki⟩, hadj_k, fun j hj ↦ hrest j.val (fun h ↦ hj (Subtype.ext h))⟩,
          hrest i (Ne.symm hki)⟩

/-- Two vertices `⟨i, u⟩` and `⟨j, v⟩` in `SimpleGraph.disjointUnion G` of connected graphs are
reachable from one another if and only if `i = j`. -/
theorem reachable_disjointUnion_iff {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (x y : Σ i, V i) :
    (disjointUnion G).Reachable x y ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih => exact hab.1.trans ih
  · rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    intro hij
    dsimp only at hij
    subst hij
    obtain ⟨p⟩ := hconn i u v
    let incl : G i →g disjointUnion G :=
      { toFun := Sigma.mk i
        map_rel' := fun hab ↦ ⟨rfl, hab⟩ }
    exact ⟨p.map incl⟩

/-- Index permutation `ι ≃ ι` induced on connected-component indices by an automorphism
`α : disjointUnion G ≃g disjointUnion G` when every `G i` is connected. -/
noncomputable def disjointUnionIndexPerm {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (α : disjointUnion G ≃g disjointUnion G) : Equiv.Perm ι where
  toFun i := (α ⟨i, Classical.choice (hconn i).nonempty⟩).1
  invFun i := (α.symm ⟨i, Classical.choice (hconn i).nonempty⟩).1
  left_inv i := by
    let u₀ := Classical.choice (hconn i).nonempty
    let k := (α ⟨i, u₀⟩).1
    let v₀ := Classical.choice (hconn k).nonempty
    have hreach : (disjointUnion G).Reachable (α ⟨i, u₀⟩) ⟨k, v₀⟩ :=
      (reachable_disjointUnion_iff hconn _ _).mpr rfl
    have hreach' : (disjointUnion G).Reachable (α.symm (α ⟨i, u₀⟩)) (α.symm ⟨k, v₀⟩) := by
      obtain ⟨p⟩ := hreach
      exact ⟨p.map α.symm.toHom⟩
    rw [α.symm_apply_apply] at hreach'
    exact ((reachable_disjointUnion_iff hconn _ _).mp hreach').symm
  right_inv i := by
    let u₀ := Classical.choice (hconn i).nonempty
    let k := (α.symm ⟨i, u₀⟩).1
    let v₀ := Classical.choice (hconn k).nonempty
    have hreach : (disjointUnion G).Reachable (α.symm ⟨i, u₀⟩) ⟨k, v₀⟩ :=
      (reachable_disjointUnion_iff hconn _ _).mpr rfl
    have hreach' : (disjointUnion G).Reachable (α (α.symm ⟨i, u₀⟩)) (α ⟨k, v₀⟩) := by
      obtain ⟨p⟩ := hreach
      exact ⟨p.map α.toHom⟩
    rw [α.apply_symm_apply] at hreach'
    exact ((reachable_disjointUnion_iff hconn _ _).mp hreach').symm

/-- First coordinate of `α ⟨i, u⟩` equals `disjointUnionIndexPerm hconn α i` for every `u : V i`. -/
theorem disjointUnionIndexPerm_fst {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (α : disjointUnion G ≃g disjointUnion G) (i : ι) (u : V i) :
    (α ⟨i, u⟩).1 = disjointUnionIndexPerm hconn α i := by
  let u₀ := Classical.choice (hconn i).nonempty
  have hreach : (disjointUnion G).Reachable ⟨i, u⟩ ⟨i, u₀⟩ :=
    (reachable_disjointUnion_iff hconn _ _).mpr rfl
  obtain ⟨p⟩ := hreach
  exact (reachable_disjointUnion_iff hconn _ _).mp ⟨p.map α.toHom⟩

@[simp]
theorem disjointUnionIndexPerm_one {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected) :
    disjointUnionIndexPerm hconn 1 = 1 := by
  ext i
  rfl

@[simp]
theorem disjointUnionIndexPerm_mul {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (α β : disjointUnion G ≃g disjointUnion G) :
    disjointUnionIndexPerm hconn (α * β) =
      disjointUnionIndexPerm hconn α * disjointUnionIndexPerm hconn β := by
  ext i
  exact disjointUnionIndexPerm_fst hconn α (disjointUnionIndexPerm hconn β i) _

@[simp]
theorem disjointUnionIndexPerm_symm {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (α : disjointUnion G ≃g disjointUnion G) :
    (disjointUnionIndexPerm hconn α).symm = disjointUnionIndexPerm hconn α.symm := by
  rfl

private lemma sigma_mk_cast_snd {ι : Type*} {V : ι → Type*} (p : Σ m, V m) {k : ι}
    (hp : p.1 = k) : (⟨k, hp ▸ p.2⟩ : Σ m, V m) = p := by
  rcases p with ⟨m, v⟩
  dsimp only at hp ⊢
  subst hp
  rfl

private noncomputable def evalDisjointUnionOnTuple {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (α : disjointUnion G ≃g disjointUnion G) (x : ∀ i : ι, V i) (k : ι) : V k :=
  let j := (disjointUnionIndexPerm hconn α).symm k
  have hk : (α ⟨j, x j⟩).1 = k :=
    (disjointUnionIndexPerm_fst hconn α j (x j)).trans
      ((disjointUnionIndexPerm hconn α).apply_symm_apply k)
  hk ▸ (α ⟨j, x j⟩).2

private lemma sigma_mk_evalDisjointUnionOnTuple {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (α : disjointUnion G ≃g disjointUnion G) (x : ∀ i : ι, V i) (k : ι) :
    (⟨k, evalDisjointUnionOnTuple hconn α x k⟩ : Σ m, V m) =
      α ⟨(disjointUnionIndexPerm hconn α).symm k, x ((disjointUnionIndexPerm hconn α).symm k)⟩ :=
  sigma_mk_cast_snd _ _

private lemma evalDisjointUnionOnTuple_comp {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (α β : disjointUnion G ≃g disjointUnion G) (x : ∀ i : ι, V i) :
    evalDisjointUnionOnTuple hconn α (evalDisjointUnionOnTuple hconn β x) =
      evalDisjointUnionOnTuple hconn (α * β) x := by
  funext k
  have h1 := sigma_mk_evalDisjointUnionOnTuple hconn α (evalDisjointUnionOnTuple hconn β x) k
  have h2 := sigma_mk_evalDisjointUnionOnTuple hconn β x ((disjointUnionIndexPerm hconn α).symm k)
  have h3 := sigma_mk_evalDisjointUnionOnTuple hconn (α * β) x k
  rw [h2] at h1
  have hperm : (disjointUnionIndexPerm hconn β).symm ((disjointUnionIndexPerm hconn α).symm k) =
      (disjointUnionIndexPerm hconn (α * β)).symm k := by
    rw [disjointUnionIndexPerm_mul]
    rfl
  change (⟨k, _⟩ : Σ m, V m) = (α * β) _ at h1
  rw [hperm] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h3.symm)).2

private lemma evalDisjointUnionOnTuple_one {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (x : ∀ i : ι, V i) :
    evalDisjointUnionOnTuple hconn 1 x = x := by
  funext k
  have h1 := sigma_mk_evalDisjointUnionOnTuple hconn 1 x k
  rw [disjointUnionIndexPerm_one] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2

private lemma evalDisjointUnionOnTuple_adj {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (α : disjointUnion G ≃g disjointUnion G) {x y : ∀ i : ι, V i}
    (hadj : (piBoxProd G).Adj x y) :
    (piBoxProd G).Adj (evalDisjointUnionOnTuple hconn α x)
      (evalDisjointUnionOnTuple hconn α y) := by
  obtain ⟨i, hi, hrest⟩ := piBoxProd_adj.mp hadj
  let k := disjointUnionIndexPerm hconn α i
  refine piBoxProd_adj.mpr ⟨k, ?_, fun k' hk' ↦ ?_⟩
  · have hsymm : (disjointUnionIndexPerm hconn α).symm k = i :=
      (disjointUnionIndexPerm hconn α).symm_apply_apply i
    have hx_sig := sigma_mk_evalDisjointUnionOnTuple hconn α x k
    have hy_sig := sigma_mk_evalDisjointUnionOnTuple hconn α y k
    rw [hsymm] at hx_sig hy_sig
    have hdu : (disjointUnion G).Adj (α ⟨i, x i⟩) (α ⟨i, y i⟩) :=
      α.map_rel_iff.mpr ((disjointUnion_adj_mk_mk G i (x i) (y i)).mpr hi)
    rw [← hx_sig, ← hy_sig, disjointUnion_adj_mk_mk] at hdu
    exact hdu
  · have hne : (disjointUnionIndexPerm hconn α).symm k' ≠ i := fun h ↦
      hk' (by rw [← (disjointUnionIndexPerm hconn α).apply_symm_apply k', h])
    have hx_sig := sigma_mk_evalDisjointUnionOnTuple hconn α x k'
    have hy_sig := sigma_mk_evalDisjointUnionOnTuple hconn α y k'
    rw [hrest _ hne] at hx_sig
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hx_sig.trans hy_sig.symm)).2

/-- Canonical group homomorphism `(disjointUnion G ≃g disjointUnion G) →*
(piBoxProd G ≃g piBoxProd G)` for any family of connected simple graphs `G`. -/
noncomputable def disjointUnionAutToPiBoxProdAutHom {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected) :
    (disjointUnion G ≃g disjointUnion G) →* (piBoxProd G ≃g piBoxProd G) where
  toFun α :=
    { toFun := evalDisjointUnionOnTuple hconn α
      invFun := evalDisjointUnionOnTuple hconn α⁻¹
      left_inv := fun x ↦ by
        rw [evalDisjointUnionOnTuple_comp, inv_mul_cancel, evalDisjointUnionOnTuple_one]
      right_inv := fun x ↦ by
        rw [evalDisjointUnionOnTuple_comp, mul_inv_cancel, evalDisjointUnionOnTuple_one]
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ by
          dsimp only [Equiv.coe_fn_mk] at h
          have h' := evalDisjointUnionOnTuple_adj hconn α⁻¹ h
          rwa [evalDisjointUnionOnTuple_comp, evalDisjointUnionOnTuple_comp, inv_mul_cancel,
            evalDisjointUnionOnTuple_one, evalDisjointUnionOnTuple_one] at h',
          evalDisjointUnionOnTuple_adj hconn α⟩ }
  map_one' := by
    ext x k
    exact congrFun (evalDisjointUnionOnTuple_one hconn x) k
  map_mul' α β := by
    ext x k
    exact (congrFun (evalDisjointUnionOnTuple_comp hconn α β x) k).symm

/-- Sigma-section identity characterizing `disjointUnionAutToPiBoxProdAutHom`: for every `α`, `x`,
and `k`, `⟨k, disjointUnionAutToPiBoxProdAutHom hconn α x k⟩ = α ⟨ρ⁻¹ k, x (ρ⁻¹ k)⟩`. -/
theorem sigma_mk_disjointUnionAutToPiBoxProdAutHom {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i : ι, (G i).Connected)
    (α : disjointUnion G ≃g disjointUnion G) (x : ∀ i : ι, V i) (k : ι) :
    (⟨k, disjointUnionAutToPiBoxProdAutHom hconn α x k⟩ : Σ m, V m) =
      α ⟨(disjointUnionIndexPerm hconn α).symm k, x ((disjointUnionIndexPerm hconn α).symm k)⟩ :=
  sigma_mk_evalDisjointUnionOnTuple hconn α x k

end DisjointUnionToBoxHom

/-! ### 3. Sabidussi's Box-Product Automorphism Group Theorem for Connected Prime Factors -/

section SabidussiBoxAut

private def castFactorIso {ι : Type*} {V : ι → Type*} (G : ∀ i : ι, SimpleGraph (V i))
    {i j : ι} (h : i = j) : G i ≃g G j :=
  h ▸ Iso.refl

private lemma sigma_castFactorIso_apply {ι : Type*} {V : ι → Type*}
    (G : ∀ i : ι, SimpleGraph (V i)) {i j : ι} (h : i = j) (u : V i) :
    (⟨j, castFactorIso G h u⟩ : Σ m, V m) = ⟨i, u⟩ := by
  subst h
  rfl

private lemma coordinate_dichotomy_of_prime {ι κ : Type*} [Finite ι]
    {V : ι → Type*} {W : κ → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} {H : ∀ k : κ, SimpleGraph (W k)}
    (hGconn : ∀ i, (G i).Connected) (hGprime : ∀ i, (G i).IsCartesianPrime)
    (hHprime : ∀ k, (H k).IsCartesianPrime)
    (φ : piBoxProd G ≃g piBoxProd H) (i : ι) (k : κ) :
    (∀ (x : ∀ j, V j) (u' : V i),
        @Function.update ι V (Classical.decEq ι) x i u' |> fun x' ↦ φ x' k = φ x k) ∨
      ∃ ψ : G i ≃g H k, ∀ x : ∀ j, V j, φ x k = ψ (x i) := by
  classical
  let RG : SimpleGraph (∀ j : {j : ι // j ≠ i}, V j.val) := piBoxProd fun j ↦ G j.val
  let RH : SimpleGraph (∀ m : {m : κ // m ≠ k}, W m.val) := piBoxProd fun m ↦ H m.val
  have hRG : RG.Connected := Connected.piBoxProd fun j ↦ hGconn j.val
  let sG := piBoxProdSplitIso G i
  let sH := piBoxProdSplitIso H k
  let Φ : (G i) □ RG ≃g (H k) □ RH := (sG.symm.trans φ).trans sH
  obtain ⟨A, B, C, D, GA, GB, GC, GD, eG₁, eH₁, eG₂, _, _, hGB, hGC, _, hinter⟩ :=
    boxProduct_common_refinement (hGconn i) hRG Φ
  have hΦ_fst : ∀ (u : V i) (r : ∀ j : {j : ι // j ≠ i}, V j.val),
      (Φ (u, r)).1 = eG₂.symm ((eG₁ u).1, (eH₁ r).1) := by
    intro u r
    have h1 := hinter (eG₁ u).1 (eG₁ u).2 (eH₁ r).1 (eH₁ r).2
    simp only [Prod.mk.eta, RelIso.symm_apply_apply] at h1
    exact congrArg Prod.fst h1
  have hsplit_upd : ∀ (x : ∀ j, V j) (u' : V i),
      sG (Function.update x i u') = (u', (sG x).2) := by
    intro x u'
    refine Prod.ext ?_ (funext fun ⟨j, hj⟩ ↦ ?_)
    · change Function.update x i u' i = u'
      exact Function.update_self i u' x
    · change Function.update x i u' j = x j
      exact Function.update_of_ne hj u' x
  by_cases hsubA : Subsingleton A
  · left
    intro x u'
    have hdec : (@Function.update ι V (Classical.decEq ι) x i u') = Function.update x i u' := by
      congr
    change φ (@Function.update ι V (Classical.decEq ι) x i u') k = φ x k
    rw [hdec]
    have h1 : φ (Function.update x i u') k = (Φ (sG (Function.update x i u'))).1 := by
      change φ _ k = (sH (φ (sG.symm (sG _)))).1
      rw [sG.symm_apply_apply]
      rfl
    have h2 : φ x k = (Φ (sG x)).1 := by
      change φ x k = (sH (φ (sG.symm (sG x)))).1
      rw [sG.symm_apply_apply]
      rfl
    rw [h1, h2, hsplit_upd, hΦ_fst, hΦ_fst]
    congr 2
    exact Subsingleton.elim _ _
  · right
    have hsubB : Subsingleton B :=
      ((hGprime i).subsingleton_or_subsingleton GA GB eG₁).resolve_left hsubA
    have hsubC : Subsingleton C :=
      ((hHprime k).subsingleton_or_subsingleton GA GC eG₂).resolve_left hsubA
    let iso₁ : G i ≃g GA := eG₁.trans (boxProdSubsingletonRightIso GA GB hsubB hGB.nonempty)
    let iso₂ : H k ≃g GA := eG₂.trans (boxProdSubsingletonRightIso GA GC hsubC hGC.nonempty)
    refine ⟨iso₁.trans iso₂.symm, fun x ↦ ?_⟩
    have h2 : φ x k = (Φ (x i, (sG x).2)).1 := by
      change φ x k = (sH (φ (sG.symm (sG x)))).1
      rw [sG.symm_apply_apply]
      rfl
    rw [h2, hΦ_fst]
    change eG₂.symm ((eG₁ (x i)).1, (eH₁ (sG x).2).1) = eG₂.symm ((eG₁ (x i)).1, _)
    congr 1
    exact Prod.ext rfl (hsubC.elim _ _)

private lemma exists_unique_coord_iso_of_prime {ι κ : Type*} [Finite ι]
    {V : ι → Type*} {W : κ → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} {H : ∀ k : κ, SimpleGraph (W k)}
    (hGconn : ∀ i, (G i).Connected) (hGprime : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ k, (H k).Connected) (hHprime : ∀ k, (H k).IsCartesianPrime)
    (φ : piBoxProd G ≃g piBoxProd H) (k : κ) :
    ∃! i : ι, ∃ ψ : G i ≃g H k, ∀ x : ∀ j, V j, φ x k = ψ (x i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∃ i : ι, ∃ ψ : G i ≃g H k, ∀ x : ∀ j, V j, φ x k = ψ (x i) := by
    by_contra hnone
    have hconst_i : ∀ (i : ι) (x : ∀ j, V j) (u' : V i),
        φ (Function.update x i u') k = φ x k := by
      intro i x u'
      have h := (coordinate_dichotomy_of_prime hGconn hGprime hHprime φ i k).resolve_right
        (not_exists.mp hnone i) x u'
      have hdec : (@Function.update ι V (Classical.decEq ι) x i u') = Function.update x i u' := by
        congr
      simpa [hdec] using h
    have hconst_all : ∀ x y : ∀ j, V j, φ x k = φ y k := by
      intro x y
      suffices ∀ (s : Finset ι) (x : ∀ j, V j), (∀ j, j ∉ s → x j = y j) → φ x k = φ y k from
        this Finset.univ x fun _ h ↦ False.elim (h (Finset.mem_univ _))
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro x hx
        have hxy : x = y := funext fun j ↦ hx j (Finset.notMem_empty j)
        rw [hxy]
      | insert i s _ ih =>
        intro x hx
        rw [← hconst_i i x (y i)]
        refine ih (Function.update x i (y i)) fun j hj ↦ ?_
        by_cases hji : j = i
        · subst hji
          exact Function.update_self j (y j) x
        · rw [Function.update_of_ne hji]
          exact hx j (by simp [hji, hj])
    obtain ⟨w₁, w₂, hw⟩ := (hHprime k).nontrivial
    let z₀ : ∀ m : κ, W m := fun m ↦ Classical.choice (hHconn m).nonempty
    let z₁ := Function.update z₀ k w₁
    let z₂ := Function.update z₀ k w₂
    have heq := hconst_all (φ.symm z₁) (φ.symm z₂)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at heq
    simp only [z₁, z₂, Function.update_self] at heq
    exact hw heq
  obtain ⟨i₀, ψ₀, hψ₀⟩ := hex
  refine ⟨i₀, ⟨ψ₀, hψ₀⟩, fun i₁ ⟨ψ₁, hψ₁⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨u₁, u₂, hu⟩ := (hGprime i₁).nontrivial
  let x₀ : ∀ j : ι, V j := fun j ↦ Classical.choice (hGconn j).nonempty
  let x₁ := Function.update x₀ i₁ u₁
  let x₂ := Function.update x₀ i₁ u₂
  have h1 : φ x₁ k = φ x₂ k := by
    rw [hψ₀ x₁, hψ₀ x₂]
    simp [x₁, x₂, Ne.symm hne]
  rw [hψ₁ x₁, hψ₁ x₂] at h1
  simp only [x₁, x₂, Function.update_self] at h1
  exact hu (ψ₁.injective h1)

/-- Injectivity of `SimpleGraph.disjointUnionAutToPiBoxProdAutHom` whenever every factor graph `G i`
is connected and has a nontrivial vertex type (`|V i| ≥ 2`). -/
theorem disjointUnionAutToPiBoxProdAutHom_injective {ι : Type*} {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (hnt : ∀ i, Nontrivial (V i)) :
    Injective (disjointUnionAutToPiBoxProdAutHom hconn) := by
  classical
  refine (injective_iff_map_eq_one _).mpr fun α hα ↦ ?_
  have heval : ∀ (x : ∀ j, V j) (k : ι),
      (⟨k, x k⟩ : Σ m, V m) =
        α ⟨(disjointUnionIndexPerm hconn α).symm k,
          x ((disjointUnionIndexPerm hconn α).symm k)⟩ := by
    intro x k
    have h1 := sigma_mk_disjointUnionAutToPiBoxProdAutHom hconn α x k
    have hxk : disjointUnionAutToPiBoxProdAutHom hconn α x k = x k :=
      congrFun (congrArg DFunLike.coe hα) x |> fun h ↦ congrFun h k
    rwa [hxk] at h1
  have hperm : ∀ k : ι, (disjointUnionIndexPerm hconn α).symm k = k := by
    intro k
    by_contra hne
    obtain ⟨u₁, u₂, hu⟩ := hnt k
    let x₀ : ∀ j : ι, V j := fun j ↦ Classical.choice (hconn j).nonempty
    let x₁ := Function.update x₀ k u₁
    let x₂ := Function.update x₀ k u₂
    have h1 := heval x₁ k
    have h2 := heval x₂ k
    simp only [x₁, x₂, Function.update_self, Function.update_of_ne hne] at h1 h2
    have heq : (⟨k, u₁⟩ : Σ m, V m) = ⟨k, u₂⟩ := h1.trans h2.symm
    exact hu (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  ext ⟨k, u⟩ : 1
  let x₀ : ∀ j : ι, V j := fun j ↦ Classical.choice (hconn j).nonempty
  have h := heval (Function.update x₀ k u) k
  rw [hperm k, Function.update_self] at h
  exact h.symm

/-- Bijectivity of `SimpleGraph.disjointUnionAutToPiBoxProdAutHom` on a finite index type when every
factor graph `G i` is connected and Cartesian prime. -/
theorem disjointUnionAutToPiBoxProdAutHom_bijective {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (hprime : ∀ i, (G i).IsCartesianPrime) :
    Bijective (disjointUnionAutToPiBoxProdAutHom hconn) := by
  classical
  refine ⟨disjointUnionAutToPiBoxProdAutHom_injective hconn (fun i ↦ (hprime i).nontrivial),
    fun φ ↦ ?_⟩
  let σ : ι → ι := fun k ↦
    (exists_unique_coord_iso_of_prime hconn hprime hconn hprime φ k).choose
  have hσ : ∀ k : ι, ∃ ψ : G (σ k) ≃g G k, ∀ x : ∀ j, V j, φ x k = ψ (x (σ k)) :=
    fun k ↦ (exists_unique_coord_iso_of_prime hconn hprime hconn hprime φ k).choose_spec.1
  choose ψ hψ using hσ
  let τ : ι → ι := fun i ↦
    (exists_unique_coord_iso_of_prime hconn hprime hconn hprime φ.symm i).choose
  have hτ : ∀ i : ι, ∃ χ : G (τ i) ≃g G i, ∀ y : ∀ j, V j, φ.symm y i = χ (y (τ i)) :=
    fun i ↦ (exists_unique_coord_iso_of_prime hconn hprime hconn hprime φ.symm i).choose_spec.1
  choose χ hχ using hτ
  have hστ : ∀ i : ι, σ (τ i) = i := by
    intro i
    by_contra hne
    obtain ⟨u₁, u₂, hu⟩ := (hprime i).nontrivial
    let x₀ : ∀ j : ι, V j := fun j ↦ Classical.choice (hconn j).nonempty
    let x₁ := Function.update x₀ i u₁
    let x₂ := Function.update x₀ i u₂
    have h1 : x₁ i = χ i (ψ (τ i) (x₁ (σ (τ i)))) := by
      conv_lhs => rw [← φ.symm_apply_apply x₁]
      rw [hχ i (φ x₁), hψ (τ i) x₁]
    have h2 : x₂ i = χ i (ψ (τ i) (x₂ (σ (τ i)))) := by
      conv_lhs => rw [← φ.symm_apply_apply x₂]
      rw [hχ i (φ x₂), hψ (τ i) x₂]
    simp only [x₁, x₂, Function.update_self, Function.update_of_ne hne] at h1 h2
    exact hu (h1.trans h2.symm)
  have hτσ : ∀ k : ι, τ (σ k) = k := by
    intro k
    by_contra hne
    obtain ⟨w₁, w₂, hw⟩ := (hprime k).nontrivial
    let y₀ : ∀ j : ι, V j := fun j ↦ Classical.choice (hconn j).nonempty
    let y₁ := Function.update y₀ k w₁
    let y₂ := Function.update y₀ k w₂
    have h1 : y₁ k = ψ k (χ (σ k) (y₁ (τ (σ k)))) := by
      conv_lhs => rw [← φ.apply_symm_apply y₁]
      rw [hψ k (φ.symm y₁), hχ (σ k) y₁]
    have h2 : y₂ k = ψ k (χ (σ k) (y₂ (τ (σ k)))) := by
      conv_lhs => rw [← φ.apply_symm_apply y₂]
      rw [hψ k (φ.symm y₂), hχ (σ k) y₂]
    simp only [y₁, y₂, Function.update_self, Function.update_of_ne hne] at h1 h2
    exact hw (h1.trans h2.symm)
  let fwdIso : ∀ i : ι, G i ≃g G (τ i) := fun i ↦
    (castFactorIso G (hστ i).symm).trans (ψ (τ i))
  let invIso : ∀ k : ι, G k ≃g G (σ k) := fun k ↦
    (castFactorIso G (hτσ k).symm).trans (χ (σ k))
  have hinv_left : ∀ (i : ι) (u : V i),
      (⟨σ (τ i), invIso (τ i) (fwdIso i u)⟩ : Σ m, V m) = ⟨i, u⟩ := by
    intro i u
    let x₀ : ∀ j : ι, V j := fun j ↦ Classical.choice (hconn j).nonempty
    let u' : V (σ (τ i)) := castFactorIso G (hστ i).symm u
    have hsig_u : (⟨σ (τ i), u'⟩ : Σ m, V m) = ⟨i, u⟩ :=
      sigma_castFactorIso_apply G (hστ i).symm u
    let x := Function.update x₀ (σ (τ i)) u'
    have hx : x i = χ i (ψ (τ i) u') := by
      have hx' : x i = χ i (ψ (τ i) (x (σ (τ i)))) := by
        conv_lhs => rw [← φ.symm_apply_apply x]
        rw [hχ i (φ x), hψ (τ i) x]
      have hx_self : x (σ (τ i)) = u' := Function.update_self (σ (τ i)) u' x₀
      rwa [hx_self] at hx'
    have hsig_x : (⟨i, x i⟩ : Σ m, V m) = ⟨σ (τ i), u'⟩ := by
      have heq_idx : i = σ (τ i) := (hστ i).symm
      have : ∀ {a b : ι} (hab : a = b) (v : V b),
          (⟨a, Function.update x₀ b v a⟩ : Σ m, V m) = ⟨b, v⟩ := by
        intro a b hab v
        subst hab
        rw [Function.update_self]
      exact this heq_idx u'
    have h1 : (⟨σ (τ i), invIso (τ i) (fwdIso i u)⟩ : Σ m, V m) = ⟨i, x i⟩ := by
      change (⟨σ (τ i), χ (σ (τ i)) (castFactorIso G (hτσ (τ i)).symm (ψ (τ i) u'))⟩ : Σ m, V m) =
        ⟨i, x i⟩
      rw [hx]
      have hhelper : ∀ {i' j' : ι} (hij : j' = i') (hτij : τ j' = τ i') (w : V (τ i')),
          (⟨j', χ j' (castFactorIso G hτij.symm w)⟩ : Σ m, V m) = ⟨i', χ i' w⟩ := by
        intro i' j' hij hτij w
        subst hij
        have hrfl : hτij.symm = rfl := Subsingleton.elim _ _
        rw [hrfl]
        rfl
      exact hhelper (hστ i) (congrArg τ (hστ i)) (ψ (τ i) u')
    exact h1.trans (hsig_x.trans hsig_u)
  have hinv_right : ∀ (k : ι) (w : V k),
      (⟨τ (σ k), fwdIso (σ k) (invIso k w)⟩ : Σ m, V m) = ⟨k, w⟩ := by
    intro k w
    let y₀ : ∀ j : ι, V j := fun j ↦ Classical.choice (hconn j).nonempty
    let w' : V (τ (σ k)) := castFactorIso G (hτσ k).symm w
    have hsig_w : (⟨τ (σ k), w'⟩ : Σ m, V m) = ⟨k, w⟩ :=
      sigma_castFactorIso_apply G (hτσ k).symm w
    let y := Function.update y₀ (τ (σ k)) w'
    have hy : y k = ψ k (χ (σ k) w') := by
      have hy' : y k = ψ k (χ (σ k) (y (τ (σ k)))) := by
        conv_lhs => rw [← φ.apply_symm_apply y]
        rw [hψ k (φ.symm y), hχ (σ k) y]
      have hy_self : y (τ (σ k)) = w' := Function.update_self (τ (σ k)) w' y₀
      rwa [hy_self] at hy'
    have hsig_y : (⟨k, y k⟩ : Σ m, V m) = ⟨τ (σ k), w'⟩ := by
      have : ∀ {a b : ι} (hab : a = b) (v : V b),
          (⟨a, Function.update y₀ b v a⟩ : Σ m, V m) = ⟨b, v⟩ := by
        intro a b hab v
        subst hab
        rw [Function.update_self]
      exact this (hτσ k).symm w'
    have h1 : (⟨τ (σ k), fwdIso (σ k) (invIso k w)⟩ : Σ m, V m) = ⟨k, y k⟩ := by
      change (⟨τ (σ k), ψ (τ (σ k)) (castFactorIso G (hστ (σ k)).symm (χ (σ k) w'))⟩ : Σ m, V m) =
        ⟨k, y k⟩
      rw [hy]
      have hhelper : ∀ {k' j' : ι} (hkj : j' = k') (hσkj : σ j' = σ k') (u : V (σ k')),
          (⟨j', ψ j' (castFactorIso G hσkj.symm u)⟩ : Σ m, V m) = ⟨k', ψ k' u⟩ := by
        intro k' j' hkj hσkj u
        subst hkj
        have hrfl : hσkj.symm = rfl := Subsingleton.elim _ _
        rw [hrfl]
        rfl
      exact hhelper (hτσ k) (congrArg σ (hτσ k)) (χ (σ k) w')
    exact h1.trans (hsig_y.trans hsig_w)
  let α : disjointUnion G ≃g disjointUnion G :=
    { toFun := fun ⟨i, u⟩ ↦ ⟨τ i, fwdIso i u⟩
      invFun := fun ⟨k, w⟩ ↦ ⟨σ k, invIso k w⟩
      left_inv := fun ⟨i, u⟩ ↦ hinv_left i u
      right_inv := fun ⟨k, w⟩ ↦ hinv_right k w
      map_rel_iff' := by
        rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
        simp only [Equiv.coe_fn_mk, disjointUnion_adj]
        constructor
        · rintro ⟨hτeq, hadj⟩
          have hi : i₁ = i₂ := by rw [← hστ i₁, ← hστ i₂, hτeq]
          cases hi
          exact ⟨rfl, (fwdIso i₁).map_rel_iff.mp hadj⟩
        · rintro ⟨hi, hadj⟩
          cases hi
          exact ⟨rfl, (fwdIso i₁).map_rel_iff.mpr hadj⟩ }
  refine ⟨α, ?_⟩
  ext x k
  have hperm_symm : (disjointUnionIndexPerm hconn α).symm k = σ k := rfl
  have hsig := sigma_mk_disjointUnionAutToPiBoxProdAutHom hconn α x k
  rw [hperm_symm] at hsig
  change (⟨k, _⟩ : Σ m, V m) = ⟨τ (σ k), fwdIso (σ k) (x (σ k))⟩ at hsig
  have hval : (⟨k, φ x k⟩ : Σ m, V m) = ⟨τ (σ k), fwdIso (σ k) (x (σ k))⟩ := by
    rw [hψ k x]
    change (⟨k, ψ k (x (σ k))⟩ : Σ m, V m) =
      ⟨τ (σ k), ψ (τ (σ k)) (castFactorIso G (hστ (σ k)).symm (x (σ k)))⟩
    have hhelper : ∀ {k' j' : ι} (hkj : j' = k') (hσkj : σ j' = σ k') (u : V (σ k')),
        (⟨k', ψ k' u⟩ : Σ m, V m) = ⟨j', ψ j' (castFactorIso G hσkj.symm u)⟩ := by
      intro k' j' hkj hσkj u
      subst hkj
      have hrfl : hσkj.symm = rfl := Subsingleton.elim _ _
      rw [hrfl]
      rfl
    exact hhelper (hτσ k) (congrArg σ (hτσ k)) (x (σ k))
  exact eq_of_heq (Sigma.mk.inj_iff.mp (hsig.trans hval.symm)).2

/-- **Sabidussi's Cartesian Product Automorphism Theorem**: for a finite family `G : ∀ i : ι,
SimpleGraph (V i)` of connected Cartesian prime simple graphs, the automorphism group of the
Cartesian box product `SimpleGraph.piBoxProd G` is canonically isomorphic to the automorphism group
of the disjoint union `SimpleGraph.disjointUnion G`. -/
noncomputable def piBoxProdAutMulEquivDisjointUnionAut {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (hprime : ∀ i, (G i).IsCartesianPrime) :
    (piBoxProd G ≃g piBoxProd G) ≃* (disjointUnion G ≃g disjointUnion G) :=
  (MulEquiv.ofBijective (disjointUnionAutToPiBoxProdAutHom hconn)
    (disjointUnionAutToPiBoxProdAutHom_bijective hconn hprime)).symm

/-- Inverse evaluation of `SimpleGraph.piBoxProdAutMulEquivDisjointUnionAut`. -/
@[simp]
theorem piBoxProdAutMulEquivDisjointUnionAut_symm_apply {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} (hconn : ∀ i, (G i).Connected)
    (hprime : ∀ i, (G i).IsCartesianPrime) (α : disjointUnion G ≃g disjointUnion G) :
    (piBoxProdAutMulEquivDisjointUnionAut hconn hprime).symm α =
      disjointUnionAutToPiBoxProdAutHom hconn α := by
  rfl

/-- Binary product corollary for non-isomorphic connected Cartesian prime factors: if `G` and `H`
are connected, Cartesian prime, and `IsEmpty (G ≃g H)`, then `(G □ H ≃g G □ H) ≃*
(G ≃g G) × (H ≃g H)`. -/
noncomputable def boxProdAutMulEquivProdAut {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hGconn : G.Connected) (hGprime : G.IsCartesianPrime)
    (hHconn : H.Connected) (hHprime : H.IsCartesianPrime)
    (hnoniso : IsEmpty (G ≃g H)) :
    (G □ H ≃g G □ H) ≃* (G ≃g G) × (H ≃g H) := by
  let fam : Bool → Type u := fun b ↦ Bool.rec V W b
  let GF : ∀ b : Bool, SimpleGraph (fam b) := fun b ↦ Bool.rec G H b
  have hfconn : ∀ b : Bool, (GF b).Connected := fun b ↦ by cases b <;> assumption
  have hfprime : ∀ b : Bool, (GF b).IsCartesianPrime := fun b ↦ by cases b <;> assumption
  let castFam : ∀ {b₁ b₂ : Bool}, b₁ = b₂ → fam b₁ → fam b₂ := fun h x ↦ h ▸ x
  have hsigma_castFam : ∀ (p : Σ m, fam m) {b : Bool} (hp : p.1 = b),
      (⟨b, castFam hp p.2⟩ : Σ m, fam m) = p := by
    rintro ⟨m, y⟩ b hp
    dsimp only at hp ⊢
    subst hp
    rfl
  let boxIso : G □ H ≃g piBoxProd GF :=
    { toFun := fun p b ↦ Bool.rec p.1 p.2 b
      invFun := fun f ↦ (f false, f true)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun b ↦ by cases b <;> rfl
      map_rel_iff' := by
        rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
        simp only [Equiv.coe_fn_mk, piBoxProd_adj, boxProd_adj]
        constructor
        · rintro ⟨b, hadj, hrest⟩
          cases b
          · exact Or.inl ⟨hadj, hrest true (by decide)⟩
          · exact Or.inr ⟨hadj, hrest false (by decide)⟩
        · rintro (⟨hv, hw⟩ | ⟨hw, hv⟩)
          · refine ⟨false, hv, fun j hj ↦ ?_⟩
            cases j
            · exact False.elim (hj rfl)
            · exact hw
          · refine ⟨true, hw, fun j hj ↦ ?_⟩
            cases j
            · exact hv
            · exact False.elim (hj rfl) }
  let autBox : (G □ H ≃g G □ H) ≃* (piBoxProd GF ≃g piBoxProd GF) :=
    { toFun := fun φ ↦ (boxIso.symm.trans φ).trans boxIso
      invFun := fun ψ ↦ (boxIso.trans ψ).trans boxIso.symm
      left_inv := fun φ ↦ by ext ⟨v, w⟩ <;> simp [RelIso.trans_apply]
      right_inv := fun ψ ↦ by
        ext f b
        change boxIso ((boxIso.symm (ψ (boxIso (boxIso.symm f))))) b = ψ f b
        rw [boxIso.apply_symm_apply, boxIso.apply_symm_apply]
      map_mul' := fun φ₁ φ₂ ↦ by
        ext f b
        change boxIso (φ₁ (φ₂ (boxIso.symm f))) b =
          boxIso (φ₁ (boxIso.symm (boxIso (φ₂ (boxIso.symm f))))) b
        rw [boxIso.symm_apply_apply] }
  let prodToDisj : (G ≃g G) × (H ≃g H) →* (disjointUnion GF ≃g disjointUnion GF) :=
    { toFun := fun pq ↦
        { toFun := fun s ↦
            match s with
            | ⟨false, v⟩ => ⟨false, pq.1 v⟩
            | ⟨true, w⟩ => ⟨true, pq.2 w⟩
          invFun := fun s ↦
            match s with
            | ⟨false, v⟩ => ⟨false, pq.1.symm v⟩
            | ⟨true, w⟩ => ⟨true, pq.2.symm w⟩
          left_inv := fun ⟨b, x⟩ ↦ by cases b <;> simp
          right_inv := fun ⟨b, x⟩ ↦ by cases b <;> simp
          map_rel_iff' := by
            rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
            cases b₁ <;> cases b₂
            · rw [Equiv.coe_fn_mk, disjointUnion_adj_mk_mk, disjointUnion_adj_mk_mk]
              exact pq.1.map_rel_iff
            · simp [disjointUnion_adj]
            · simp [disjointUnion_adj]
            · rw [Equiv.coe_fn_mk, disjointUnion_adj_mk_mk, disjointUnion_adj_mk_mk]
              exact pq.2.map_rel_iff }
      map_one' := by ext ⟨b, x⟩ <;> cases b <;> rfl
      map_mul' := fun pq₁ pq₂ ↦ by ext ⟨b, x⟩ <;> cases b <;> rfl }
  have hbij : Bijective prodToDisj := by
    refine ⟨fun pq₁ pq₂ h ↦ ?_, fun α ↦ ?_⟩
    · refine Prod.ext (by ext v; exact eq_of_heq (Sigma.mk.inj_iff.mp
        (congrArg (fun γ : disjointUnion GF ≃g disjointUnion GF ↦ γ ⟨false, v⟩) h)).2)
        (by ext w; exact eq_of_heq (Sigma.mk.inj_iff.mp
          (congrArg (fun γ : disjointUnion GF ≃g disjointUnion GF ↦ γ ⟨true, w⟩) h)).2)
    · have hfix_false : disjointUnionIndexPerm hfconn α false = false := by
        rcases h : disjointUnionIndexPerm hfconn α false with _ | _
        · rfl
        · exfalso
          have hsym_true_f : disjointUnionIndexPerm hfconn α.symm true = false := by
            rw [← disjointUnionIndexPerm_symm]
            exact (Equiv.symm_apply_eq _).mpr h.symm
          let fTo : V → W := fun v ↦
            castFam ((disjointUnionIndexPerm_fst hfconn α false v).trans h) (α ⟨false, v⟩).2
          let fInv : W → V := fun w ↦
            castFam ((disjointUnionIndexPerm_fst hfconn α.symm true w).trans hsym_true_f)
              (α.symm ⟨true, w⟩).2
          let f : G ≃g H :=
            { toFun := fTo
              invFun := fInv
              left_inv := fun v ↦ by
                have h1 := hsigma_castFam (α ⟨false, v⟩)
                  ((disjointUnionIndexPerm_fst hfconn α false v).trans h)
                have h2 := hsigma_castFam (α.symm ⟨true, fTo v⟩)
                  ((disjointUnionIndexPerm_fst hfconn α.symm true (fTo v)).trans hsym_true_f)
                have hchain : (⟨false, fInv (fTo v)⟩ : Σ m, fam m) = ⟨false, v⟩ :=
                  h2.trans ((congrArg α.symm h1).trans (α.symm_apply_apply ⟨false, v⟩))
                exact eq_of_heq (Sigma.mk.inj_iff.mp hchain).2
              right_inv := fun w ↦ by
                have h1 := hsigma_castFam (α.symm ⟨true, w⟩)
                  ((disjointUnionIndexPerm_fst hfconn α.symm true w).trans hsym_true_f)
                have h2 := hsigma_castFam (α ⟨false, fInv w⟩)
                  ((disjointUnionIndexPerm_fst hfconn α false (fInv w)).trans h)
                have hchain : (⟨true, fTo (fInv w)⟩ : Σ m, fam m) = ⟨true, w⟩ :=
                  h2.trans ((congrArg α h1).trans (α.apply_symm_apply ⟨true, w⟩))
                exact eq_of_heq (Sigma.mk.inj_iff.mp hchain).2
              map_rel_iff' := by
                intro v₁ v₂
                have h1 := hsigma_castFam (α ⟨false, v₁⟩)
                  ((disjointUnionIndexPerm_fst hfconn α false v₁).trans h)
                have h2 := hsigma_castFam (α ⟨false, v₂⟩)
                  ((disjointUnionIndexPerm_fst hfconn α false v₂).trans h)
                have hdu : (disjointUnion GF).Adj (α ⟨false, v₁⟩) (α ⟨false, v₂⟩) ↔
                    G.Adj v₁ v₂ := by
                  rw [α.map_rel_iff, disjointUnion_adj_mk_mk]
                rw [← h1, ← h2, disjointUnion_adj_mk_mk] at hdu
                exact hdu }
          exact hnoniso.false f
      have hfix_true : disjointUnionIndexPerm hfconn α true = true := by
        rcases h : disjointUnionIndexPerm hfconn α true with _ | _
        · exfalso
          have hinj := (disjointUnionIndexPerm hfconn α).injective (h.trans hfix_false.symm)
          exact Bool.noConfusion hinj
        · rfl
      have hsym_false : disjointUnionIndexPerm hfconn α.symm false = false := by
        rw [← disjointUnionIndexPerm_symm]
        exact (Equiv.symm_apply_eq _).mpr hfix_false.symm
      have hsym_true : disjointUnionIndexPerm hfconn α.symm true = true := by
        rw [← disjointUnionIndexPerm_symm]
        exact (Equiv.symm_apply_eq _).mpr hfix_true.symm
      let gTo : V → V := fun v ↦
        castFam ((disjointUnionIndexPerm_fst hfconn α false v).trans hfix_false) (α ⟨false, v⟩).2
      let gInv : V → V := fun v ↦
        castFam ((disjointUnionIndexPerm_fst hfconn α.symm false v).trans hsym_false)
          (α.symm ⟨false, v⟩).2
      let αG : G ≃g G :=
        { toFun := gTo
          invFun := gInv
          left_inv := fun v ↦ by
            have h1 := hsigma_castFam (α ⟨false, v⟩)
              ((disjointUnionIndexPerm_fst hfconn α false v).trans hfix_false)
            have h2 := hsigma_castFam (α.symm ⟨false, gTo v⟩)
              ((disjointUnionIndexPerm_fst hfconn α.symm false (gTo v)).trans hsym_false)
            have hchain : (⟨false, gInv (gTo v)⟩ : Σ m, fam m) = ⟨false, v⟩ :=
              h2.trans ((congrArg α.symm h1).trans (α.symm_apply_apply ⟨false, v⟩))
            exact eq_of_heq (Sigma.mk.inj_iff.mp hchain).2
          right_inv := fun v ↦ by
            have h1 := hsigma_castFam (α.symm ⟨false, v⟩)
              ((disjointUnionIndexPerm_fst hfconn α.symm false v).trans hsym_false)
            have h2 := hsigma_castFam (α ⟨false, gInv v⟩)
              ((disjointUnionIndexPerm_fst hfconn α false (gInv v)).trans hfix_false)
            have hchain : (⟨false, gTo (gInv v)⟩ : Σ m, fam m) = ⟨false, v⟩ :=
              h2.trans ((congrArg α h1).trans (α.apply_symm_apply ⟨false, v⟩))
            exact eq_of_heq (Sigma.mk.inj_iff.mp hchain).2
          map_rel_iff' := by
            intro v₁ v₂
            have h1 := hsigma_castFam (α ⟨false, v₁⟩)
              ((disjointUnionIndexPerm_fst hfconn α false v₁).trans hfix_false)
            have h2 := hsigma_castFam (α ⟨false, v₂⟩)
              ((disjointUnionIndexPerm_fst hfconn α false v₂).trans hfix_false)
            have hdu : (disjointUnion GF).Adj (α ⟨false, v₁⟩) (α ⟨false, v₂⟩) ↔ G.Adj v₁ v₂ := by
              rw [α.map_rel_iff, disjointUnion_adj_mk_mk]
            rw [← h1, ← h2, disjointUnion_adj_mk_mk] at hdu
            exact hdu }
      let hTo : W → W := fun w ↦
        castFam ((disjointUnionIndexPerm_fst hfconn α true w).trans hfix_true) (α ⟨true, w⟩).2
      let hInv : W → W := fun w ↦
        castFam ((disjointUnionIndexPerm_fst hfconn α.symm true w).trans hsym_true)
          (α.symm ⟨true, w⟩).2
      let αH : H ≃g H :=
        { toFun := hTo
          invFun := hInv
          left_inv := fun w ↦ by
            have h1 := hsigma_castFam (α ⟨true, w⟩)
              ((disjointUnionIndexPerm_fst hfconn α true w).trans hfix_true)
            have h2 := hsigma_castFam (α.symm ⟨true, hTo w⟩)
              ((disjointUnionIndexPerm_fst hfconn α.symm true (hTo w)).trans hsym_true)
            have hchain : (⟨true, hInv (hTo w)⟩ : Σ m, fam m) = ⟨true, w⟩ :=
              h2.trans ((congrArg α.symm h1).trans (α.symm_apply_apply ⟨true, w⟩))
            exact eq_of_heq (Sigma.mk.inj_iff.mp hchain).2
          right_inv := fun w ↦ by
            have h1 := hsigma_castFam (α.symm ⟨true, w⟩)
              ((disjointUnionIndexPerm_fst hfconn α.symm true w).trans hsym_true)
            have h2 := hsigma_castFam (α ⟨true, hInv w⟩)
              ((disjointUnionIndexPerm_fst hfconn α true (hInv w)).trans hfix_true)
            have hchain : (⟨true, hTo (hInv w)⟩ : Σ m, fam m) = ⟨true, w⟩ :=
              h2.trans ((congrArg α h1).trans (α.apply_symm_apply ⟨true, w⟩))
            exact eq_of_heq (Sigma.mk.inj_iff.mp hchain).2
          map_rel_iff' := by
            intro w₁ w₂
            have h1 := hsigma_castFam (α ⟨true, w₁⟩)
              ((disjointUnionIndexPerm_fst hfconn α true w₁).trans hfix_true)
            have h2 := hsigma_castFam (α ⟨true, w₂⟩)
              ((disjointUnionIndexPerm_fst hfconn α true w₂).trans hfix_true)
            have hdu : (disjointUnion GF).Adj (α ⟨true, w₁⟩) (α ⟨true, w₂⟩) ↔ H.Adj w₁ w₂ := by
              rw [α.map_rel_iff, disjointUnion_adj_mk_mk]
            rw [← h1, ← h2, disjointUnion_adj_mk_mk] at hdu
            exact hdu }
      refine ⟨(αG, αH), ?_⟩
      ext ⟨b, x⟩ : 1
      cases b
      · exact hsigma_castFam (α ⟨false, x⟩)
          ((disjointUnionIndexPerm_fst hfconn α false x).trans hfix_false)
      · exact hsigma_castFam (α ⟨true, x⟩)
          ((disjointUnionIndexPerm_fst hfconn α true x).trans hfix_true)
  exact (autBox.trans (piBoxProdAutMulEquivDisjointUnionAut hfconn hfprime)).trans
    (MulEquiv.ofBijective prodToDisj hbij).symm

/-- Nontrivial witness on `K₂ □ K₃`: `⊤ : SimpleGraph (Fin 2)` and `⊤ : SimpleGraph (Fin 3)` are
connected, Cartesian prime, and non-isomorphic, so `Aut(K₂ □ K₃) ≃* Aut(K₂) × Aut(K₃)`. -/
theorem boxProd_top_fin_two_three_aut_witness :
    Nonempty ((((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))) ≃g
      ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)))) ≃*
      ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) ×
        ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)))) ∧
      Nontrivial (((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))) ≃g
        ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)))) := by
  have hnoniso : IsEmpty ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 3))) :=
    ⟨fun e ↦ absurd (Fintype.card_congr e.toEquiv) (by decide)⟩
  let eqv := boxProdAutMulEquivProdAut SimpleGraph.connected_top isCartesianPrime_top
    SimpleGraph.connected_top isCartesianPrime_top hnoniso
  refine ⟨⟨eqv⟩, ?_⟩
  let τ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.swap (0 : Fin 2) 1
      map_rel_iff' := by simp }
  refine ⟨⟨1, eqv.symm (τ, 1), fun h ↦ ?_⟩⟩
  have h' : (1 : ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) ×
      ((⊤ : SimpleGraph (Fin 3)) ≃g (⊤ : SimpleGraph (Fin 3)))) = (τ, 1) := by
    simpa using congrArg eqv h
  have h0 : (1 : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) 0 = τ 0 :=
    congrArg (fun φ : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) ↦ φ 0)
      (Prod.mk.inj h').1
  exact absurd h0 (by decide)

end SabidussiBoxAut

end SimpleGraph
