/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.AffineProduct
public import PaperLib.Combinatorics.SimpleGraph.PairStability.BoxProductRefinement
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Order.Group.End

import Mathlib.Algebra.Group.Pi.Torsion
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cartesian Prime Factorization of Finite Connected Simple Graphs

This module establishes the bridge isomorphisms for indexed Cartesian box products
`SimpleGraph.piBoxProd`, the existence of Cartesian prime factorizations for finite connected
nontrivial simple graphs, the Sabidussi–Vizing unique prime factorization theorem in coordinate
form (together with functoriality and the coordinate-permutation homomorphism on automorphisms),
and subproduct refinement for binary box-product decompositions.

## Main declarations

- **Bridge isomorphisms**: `SimpleGraph.piBoxProdIsoOfUnique`, `SimpleGraph.piBoxProdFinOneIso`,
  `SimpleGraph.piBoxProdReindex`, `SimpleGraph.piBoxProdMap`,
  `SimpleGraph.boxProdPiBoxProdIso`, `SimpleGraph.boxProdPiBoxProdSumElimIso`.
- **Existence**: `SimpleGraph.exists_piBoxProd_isCartesianPrime`.
- **Sabidussi–Vizing uniqueness & functoriality**:
  `SimpleGraph.existsUnique_coordEquiv_of_piBoxProd_iso`, `SimpleGraph.coordEquiv`,
  `SimpleGraph.factorIso`, `SimpleGraph.piBoxProd_apply_coordEquiv`,
  `SimpleGraph.eq_coordEquiv_of_exists_factorIso`, `SimpleGraph.coordEquiv_refl`,
  `SimpleGraph.coordEquiv_symm`, `SimpleGraph.coordEquiv_trans`,
  `SimpleGraph.boxProdCoordPermHom`, `SimpleGraph.boxProdCoordPermHom_apply`.
- **Subproduct refinement**: `SimpleGraph.exists_subset_iso_of_boxProd_iso_piBoxProd`.
- **Witness**: `SimpleGraph.boxProdCoordPermHom_top_fin_two_swap_ne_one`.

## References

* Yuanming Luo, Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs*, arXiv:2610.14135
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Bridge Isomorphisms for Indexed Cartesian Box Products -/

section Bridges

universe u

/-- A single-index Cartesian box product over a `Unique` index type is isomorphic to its unique
factor `G default`. -/
def piBoxProdIsoOfUnique {ι : Type*} [Unique ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) : piBoxProd G ≃g G default where
  toFun x := x default
  invFun v i := cast (congrArg V (Unique.eq_default i).symm) v
  left_inv x := funext fun i ↦
    eq_of_heq ((cast_heq _ _).trans (congr_arg_heq x (Unique.eq_default i).symm))
  right_inv v := cast_eq _ v
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, piBoxProd_adj]
    refine ⟨fun h ↦ ⟨default, h, fun j hj ↦ absurd (Unique.eq_default j) hj⟩, ?_⟩
    rintro ⟨i, hi, _⟩
    rw [Unique.eq_default i] at hi
    exact hi

/-- Definitional characterization of the forward map of `SimpleGraph.piBoxProdIsoOfUnique`. -/
lemma piBoxProdIsoOfUnique_def {ι : Type*} [Unique ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) :
    (piBoxProdIsoOfUnique G : (∀ i, V i) → V default) = fun x ↦ x default := by
  dsimp [piBoxProdIsoOfUnique]

@[simp, grind =]
lemma piBoxProdIsoOfUnique_apply {ι : Type*} [Unique ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    piBoxProdIsoOfUnique G x = x default := by
  dsimp [piBoxProdIsoOfUnique]

@[simp, grind =]
lemma piBoxProdIsoOfUnique_symm_apply {ι : Type*} [Unique ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (v : V default) (i : ι) :
    (piBoxProdIsoOfUnique G).symm v i = cast (congrArg V (Unique.eq_default i).symm) v := by
  dsimp [piBoxProdIsoOfUnique]

/-- A 1-factor Cartesian box product indexed by `Fin 1` is isomorphic to `G 0`. -/
def piBoxProdFinOneIso {V : Fin 1 → Type*} (G : ∀ i, SimpleGraph (V i)) :
    piBoxProd G ≃g G 0 where
  toFun x := x 0
  invFun v i := cast (congrArg V (Fin.eq_zero i).symm) v
  left_inv x := funext fun i ↦
    eq_of_heq ((cast_heq _ _).trans (congr_arg_heq x (Fin.eq_zero i).symm))
  right_inv v := cast_eq _ v
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, piBoxProd_adj]
    refine ⟨fun h ↦ ⟨0, h, fun j hj ↦ absurd (Fin.eq_zero j) hj⟩, ?_⟩
    rintro ⟨i, hi, _⟩
    rw [Fin.eq_zero i] at hi
    exact hi

/-- Definitional characterization of the forward map of `SimpleGraph.piBoxProdFinOneIso`. -/
lemma piBoxProdFinOneIso_def {V : Fin 1 → Type*} (G : ∀ i, SimpleGraph (V i)) :
    (piBoxProdFinOneIso G : (∀ i, V i) → V 0) = fun x ↦ x 0 := by
  dsimp [piBoxProdFinOneIso]

@[simp, grind =]
lemma piBoxProdFinOneIso_apply {V : Fin 1 → Type*} (G : ∀ i, SimpleGraph (V i))
    (x : ∀ i, V i) : piBoxProdFinOneIso G x = x 0 := by
  dsimp [piBoxProdFinOneIso]

@[simp, grind =]
lemma piBoxProdFinOneIso_symm_apply {V : Fin 1 → Type*} (G : ∀ i, SimpleGraph (V i))
    (v : V 0) (i : Fin 1) :
    (piBoxProdFinOneIso G).symm v i = cast (congrArg V (Fin.eq_zero i).symm) v := by
  dsimp [piBoxProdFinOneIso]

/-- Reindexing an indexed Cartesian box product along an equivalence `e : ι ≃ κ` yields a graph
isomorphism `piBoxProd G ≃g piBoxProd (fun k ↦ G (e.symm k))`. -/
def piBoxProdReindex {ι κ : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i)) (e : ι ≃ κ) :
    piBoxProd G ≃g piBoxProd (fun k ↦ G (e.symm k)) where
  toEquiv := Equiv.piCongrLeft' V e
  map_rel_iff' {x y} := by
    have key : ∀ {a b : ι}, a = b → x a = y a → x b = y b := by
      rintro a _ rfl; exact id
    have keyAdj : ∀ {a b : ι}, a = b → (G b).Adj (x b) (y b) → (G a).Adj (x a) (y a) := by
      rintro a _ rfl; exact id
    simp only [Equiv.piCongrLeft'_apply, piBoxProd_adj]
    constructor
    · rintro ⟨k, hk, heq⟩
      exact ⟨e.symm k, hk, fun j hj ↦
        key (e.symm_apply_apply j) (heq (e j) fun h ↦ hj (e.symm_apply_eq.mpr h.symm).symm)⟩
    · rintro ⟨i, hi, heq⟩
      exact ⟨e i, keyAdj (e.symm_apply_apply i) hi, fun k hk ↦
        heq (e.symm k) fun h ↦ hk (e.eq_symm_apply.mp h.symm).symm⟩

/-- Definitional characterization of the underlying equivalence of
`SimpleGraph.piBoxProdReindex`. -/
lemma piBoxProdReindex_def {ι κ : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (e : ι ≃ κ) :
    (piBoxProdReindex G e).toEquiv = Equiv.piCongrLeft' V e := by
  dsimp [piBoxProdReindex]

@[simp, grind =]
lemma piBoxProdReindex_apply {ι κ : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (e : ι ≃ κ) (x : ∀ i, V i) (k : κ) :
    piBoxProdReindex G e x k = x (e.symm k) := by
  dsimp [piBoxProdReindex]
  exact Equiv.piCongrLeft'_apply V e x k

@[simp, grind =]
lemma piBoxProdReindex_symm_apply_apply {ι κ : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (e : ι ≃ κ) (y : ∀ k, V (e.symm k)) (k : κ) :
    (piBoxProdReindex G e).symm y (e.symm k) = y k := by
  dsimp [piBoxProdReindex]
  exact Equiv.piCongrLeft'_symm_apply_apply V e y k

/-- Factorwise graph isomorphisms induce a graph isomorphism between indexed Cartesian box
products. -/
def piBoxProdMap {ι : Type*} {V W : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {H : ∀ i, SimpleGraph (W i)} (σ : ∀ i, G i ≃g H i) :
    piBoxProd G ≃g piBoxProd H where
  toEquiv := Equiv.piCongrRight fun i ↦ (σ i).toEquiv
  map_rel_iff' {x y} := by
    simp only [Equiv.piCongrRight_apply, RelIso.coe_fn_toEquiv, piBoxProd_adj]
    exact exists_congr fun i ↦ and_congr (σ i).map_adj_iff
      (forall_congr' fun j ↦ imp_congr_right fun _ ↦ (σ j).apply_eq_iff_eq)

/-- Definitional characterization of the forward map of `SimpleGraph.piBoxProdMap`. -/
lemma piBoxProdMap_def {ι : Type*} {V W : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {H : ∀ i, SimpleGraph (W i)} (σ : ∀ i, G i ≃g H i) :
    (piBoxProdMap σ : (∀ i, V i) → (∀ i, W i)) = fun x i ↦ σ i (x i) := by
  dsimp [piBoxProdMap]
  rfl

@[simp, grind =]
lemma piBoxProdMap_apply {ι : Type*} {V W : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {H : ∀ i, SimpleGraph (W i)} (σ : ∀ i, G i ≃g H i) (x : ∀ i, V i) (i : ι) :
    piBoxProdMap σ x i = σ i (x i) := by
  dsimp [piBoxProdMap]
  rfl

@[simp, grind =]
lemma piBoxProdMap_symm_apply {ι : Type*} {V W : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {H : ∀ i, SimpleGraph (W i)} (σ : ∀ i, G i ≃g H i) (y : ∀ i, W i) (i : ι) :
    (piBoxProdMap σ).symm y i = (σ i).symm (y i) := by
  dsimp [piBoxProdMap]
  rfl

/-- Binary Cartesian box product of two indexed box products, identified with the indexed box
product over the disjoint sum of index types. -/
def boxProdPiBoxProdIso {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j)) :
    (piBoxProd G₁) □ (piBoxProd G₂) ≃g
      piBoxProd (Sum.rec (motive := fun s ↦ SimpleGraph (Sum.elim V₁ V₂ s)) G₁ G₂) where
  toFun p s := match s with | .inl i => p.1 i | .inr j => p.2 j
  invFun y := (fun i ↦ y (.inl i), fun j ↦ y (.inr j))
  left_inv _ := Prod.ext rfl rfl
  right_inv y := funext fun s ↦ by cases s <;> rfl
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, piBoxProd_adj, boxProd_adj, Sum.exists, Sum.forall,
      Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (⟨i, hi, heq₁, heq₂⟩ | ⟨j, hj, heq₁, heq₂⟩)
      · exact Or.inl ⟨⟨i, hi, fun i' hi' ↦ heq₁ i' (fun h ↦ hi' (Sum.inl.inj h))⟩,
          funext fun j' ↦ heq₂ j' (by simp)⟩
      · exact Or.inr ⟨⟨j, hj, fun j' hj' ↦ heq₂ j' (fun h ↦ hj' (Sum.inr.inj h))⟩,
          funext fun i' ↦ heq₁ i' (by simp)⟩
    · rintro (⟨⟨i, hi, heq⟩, h₂⟩ | ⟨⟨j, hj, heq⟩, h₁⟩)
      · exact Or.inl ⟨i, hi, fun i' hi' ↦ heq i' (fun h ↦ hi' (congrArg Sum.inl h)),
          fun j' _ ↦ congrFun h₂ j'⟩
      · exact Or.inr ⟨j, hj, fun i' _ ↦ congrFun h₁ i',
          fun j' hj' ↦ heq j' (fun h ↦ hj' (congrArg Sum.inr h))⟩

/-- Definitional characterization of the forward map of `SimpleGraph.boxProdPiBoxProdIso`. -/
lemma boxProdPiBoxProdIso_def {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j))
    (p : (∀ i, V₁ i) × (∀ j, V₂ j)) :
    boxProdPiBoxProdIso G₁ G₂ p =
      fun s ↦ match s with | .inl i => p.1 i | .inr j => p.2 j := by
  dsimp [boxProdPiBoxProdIso]
  rfl

@[simp, grind =]
lemma boxProdPiBoxProdIso_apply_inl {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j))
    (p : (∀ i, V₁ i) × (∀ j, V₂ j)) (i : ι₁) :
    boxProdPiBoxProdIso G₁ G₂ p (.inl i) = p.1 i := by
  dsimp [boxProdPiBoxProdIso]

@[simp, grind =]
lemma boxProdPiBoxProdIso_apply_inr {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j))
    (p : (∀ i, V₁ i) × (∀ j, V₂ j)) (j : ι₂) :
    boxProdPiBoxProdIso G₁ G₂ p (.inr j) = p.2 j := by
  dsimp [boxProdPiBoxProdIso]

@[simp, grind =]
lemma boxProdPiBoxProdIso_symm_apply_fst {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j))
    (y : ∀ s : ι₁ ⊕ ι₂, Sum.elim V₁ V₂ s) (i : ι₁) :
    ((boxProdPiBoxProdIso G₁ G₂).symm y).1 i = y (.inl i) := by
  dsimp [boxProdPiBoxProdIso]

@[simp, grind =]
lemma boxProdPiBoxProdIso_symm_apply_snd {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (G₁ : ∀ i, SimpleGraph (V₁ i)) (G₂ : ∀ j, SimpleGraph (V₂ j))
    (y : ∀ s : ι₁ ⊕ ι₂, Sum.elim V₁ V₂ s) (j : ι₂) :
    ((boxProdPiBoxProdIso G₁ G₂).symm y).2 j = y (.inr j) := by
  dsimp [boxProdPiBoxProdIso]

/-- Constant-vertex-type specialization of `SimpleGraph.boxProdPiBoxProdIso` using `Sum.elim`. -/
def boxProdPiBoxProdSumElimIso {ι₁ ι₂ : Type*} {V : Type u}
    (G₁ : ι₁ → SimpleGraph V) (G₂ : ι₂ → SimpleGraph V) :
    (piBoxProd G₁) □ (piBoxProd G₂) ≃g piBoxProd (Sum.elim G₁ G₂) where
  toFun p := Sum.elim p.1 p.2
  invFun y := (fun i ↦ y (.inl i), fun j ↦ y (.inr j))
  left_inv _ := Prod.ext rfl rfl
  right_inv y := funext fun s ↦ by cases s <;> rfl
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, piBoxProd_adj, boxProd_adj, Sum.exists, Sum.forall,
      Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro (⟨i, hi, heq₁, heq₂⟩ | ⟨j, hj, heq₁, heq₂⟩)
      · exact Or.inl ⟨⟨i, hi, fun i' hi' ↦ heq₁ i' (fun h ↦ hi' (Sum.inl.inj h))⟩,
          funext fun j' ↦ heq₂ j' (by simp)⟩
      · exact Or.inr ⟨⟨j, hj, fun j' hj' ↦ heq₂ j' (fun h ↦ hj' (Sum.inr.inj h))⟩,
          funext fun i' ↦ heq₁ i' (by simp)⟩
    · rintro (⟨⟨i, hi, heq⟩, h₂⟩ | ⟨⟨j, hj, heq⟩, h₁⟩)
      · exact Or.inl ⟨i, hi, fun i' hi' ↦ heq i' (fun h ↦ hi' (congrArg Sum.inl h)),
          fun j' _ ↦ congrFun h₂ j'⟩
      · exact Or.inr ⟨j, hj, fun i' _ ↦ congrFun h₁ i',
          fun j' hj' ↦ heq j' (fun h ↦ hj' (congrArg Sum.inr h))⟩

@[simp, grind =]
lemma boxProdPiBoxProdSumElimIso_apply_inl {ι₁ ι₂ : Type*} {V : Type u}
    (G₁ : ι₁ → SimpleGraph V) (G₂ : ι₂ → SimpleGraph V)
    (p : (ι₁ → V) × (ι₂ → V)) (i : ι₁) :
    boxProdPiBoxProdSumElimIso G₁ G₂ p (.inl i) = p.1 i := by
  dsimp [boxProdPiBoxProdSumElimIso]

@[simp, grind =]
lemma boxProdPiBoxProdSumElimIso_apply_inr {ι₁ ι₂ : Type*} {V : Type u}
    (G₁ : ι₁ → SimpleGraph V) (G₂ : ι₂ → SimpleGraph V)
    (p : (ι₁ → V) × (ι₂ → V)) (j : ι₂) :
    boxProdPiBoxProdSumElimIso G₁ G₂ p (.inr j) = p.2 j := by
  dsimp [boxProdPiBoxProdSumElimIso]

@[simp, grind =]
lemma boxProdPiBoxProdSumElimIso_symm_apply_fst {ι₁ ι₂ : Type*} {V : Type u}
    (G₁ : ι₁ → SimpleGraph V) (G₂ : ι₂ → SimpleGraph V)
    (y : ι₁ ⊕ ι₂ → V) (i : ι₁) :
    ((boxProdPiBoxProdSumElimIso G₁ G₂).symm y).1 i = y (.inl i) := by
  dsimp [boxProdPiBoxProdSumElimIso]

@[simp, grind =]
lemma boxProdPiBoxProdSumElimIso_symm_apply_snd {ι₁ ι₂ : Type*} {V : Type u}
    (G₁ : ι₁ → SimpleGraph V) (G₂ : ι₂ → SimpleGraph V)
    (y : ι₁ ⊕ ι₂ → V) (j : ι₂) :
    ((boxProdPiBoxProdSumElimIso G₁ G₂).symm y).2 j = y (.inr j) := by
  dsimp [boxProdPiBoxProdSumElimIso]

end Bridges

/-! ### 2. Existence of Prime Factorization -/

section Existence

universe u

private theorem exists_piBoxProd_isCartesianPrime_aux :
    ∀ (n : ℕ) {V : Type u} [Finite V] (G : SimpleGraph V),
      Nat.card V = n → G.Connected → Nontrivial V →
      ∃ (r : ℕ) (_ : 0 < r) (W : Fin r → Type u) (F : ∀ i, SimpleGraph (W i)),
        (∀ i, Finite (W i)) ∧ (∀ i, (F i).Connected) ∧
        (∀ i, (F i).IsCartesianPrime) ∧ Nonempty (G ≃g piBoxProd F) := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro V _ G hcard hconn hnontriv
    by_cases hprime : G.IsCartesianPrime
    · refine ⟨1, Nat.one_pos, fun _ ↦ V, fun _ ↦ G, fun _ ↦ inferInstance,
        fun _ ↦ hconn, fun _ ↦ hprime, ?_⟩
      exact ⟨(piBoxProdFinOneIso (fun _ : Fin 1 ↦ G)).symm⟩
    · have hnot : ¬ ∀ {A B : Type u} (GA : SimpleGraph A) (GB : SimpleGraph B),
          Nonempty (G ≃g GA □ GB) → Subsingleton A ∨ Subsingleton B := by
        intro hall
        exact hprime (isCartesianPrime_iff.mpr ⟨hnontriv, hall⟩)
      push Not at hnot
      obtain ⟨A, B, GA, GB, ⟨ψ⟩, hAnontriv, hBnontriv⟩ := hnot
      have hAB_conn : (GA □ GB).Connected := ψ.connected_iff.mp hconn
      have ⟨hGA_conn, hGB_conn⟩ := connected_boxProd.mp hAB_conn
      have hfin_AB : Finite (A × B) := Finite.of_equiv V ψ.toEquiv
      have hfin_A : Finite A :=
        let b₀ : B := Classical.choice hBnontriv.to_nonempty
        Finite.of_injective (fun a ↦ (a, b₀)) fun _ _ h ↦ (Prod.ext_iff.mp h).1
      have hfin_B : Finite B :=
        let a₀ : A := Classical.choice hAnontriv.to_nonempty
        Finite.of_injective (fun b ↦ (a₀, b)) fun _ _ h ↦ (Prod.ext_iff.mp h).2
      have hprod_card : Nat.card A * Nat.card B = n := by
        rw [← Nat.card_prod, ← Nat.card_congr ψ.toEquiv, hcard]
      have h1A : 1 < Nat.card A := Finite.one_lt_card_iff_nontrivial.mpr hAnontriv
      have h1B : 1 < Nat.card B := Finite.one_lt_card_iff_nontrivial.mpr hBnontriv
      have hltA : Nat.card A < n := by
        calc Nat.card A = Nat.card A * 1 := (mul_one _).symm
          _ < Nat.card A * Nat.card B := mul_lt_mul_of_pos_left h1B (by omega)
          _ = n := hprod_card
      have hltB : Nat.card B < n := by
        calc Nat.card B = 1 * Nat.card B := (one_mul _).symm
          _ < Nat.card A * Nat.card B := mul_lt_mul_of_pos_right h1A (by omega)
          _ = n := hprod_card
      obtain ⟨r₁, hr₁, W₁, F₁, hW₁_fin, hF₁_conn, hF₁_prime, ⟨e₁⟩⟩ :=
        ih (Nat.card A) hltA GA rfl hGA_conn hAnontriv
      obtain ⟨r₂, hr₂, W₂, F₂, hW₂_fin, hF₂_conn, hF₂_prime, ⟨e₂⟩⟩ :=
        ih (Nat.card B) hltB GB rfl hGB_conn hBnontriv
      let W : Fin (r₁ + r₂) → Type u := fun k ↦ Sum.elim W₁ W₂ (finSumFinEquiv.symm k)
      let F : ∀ k : Fin (r₁ + r₂), SimpleGraph (W k) :=
        fun k ↦ Sum.rec (motive := fun s ↦ SimpleGraph (Sum.elim W₁ W₂ s)) F₁ F₂
          (finSumFinEquiv.symm k)
      have hW_fin : ∀ s : Fin r₁ ⊕ Fin r₂, Finite (Sum.elim W₁ W₂ s) := by
        rintro (i | j)
        · exact hW₁_fin i
        · exact hW₂_fin j
      have hF_conn : ∀ s : Fin r₁ ⊕ Fin r₂,
          (Sum.rec (motive := fun s ↦ SimpleGraph (Sum.elim W₁ W₂ s))
            F₁ F₂ s).Connected := fun s ↦ match s with
        | .inl i => hF₁_conn i
        | .inr j => hF₂_conn j
      have hF_prime : ∀ s : Fin r₁ ⊕ Fin r₂,
          (Sum.rec (motive := fun s ↦ SimpleGraph (Sum.elim W₁ W₂ s))
            F₁ F₂ s).IsCartesianPrime := fun s ↦ match s with
        | .inl i => hF₁_prime i
        | .inr j => hF₂_prime j
      refine ⟨r₁ + r₂, Nat.add_pos_left hr₁ r₂, W, F,
        fun k ↦ hW_fin (finSumFinEquiv.symm k),
        fun k ↦ hF_conn (finSumFinEquiv.symm k),
        fun k ↦ hF_prime (finSumFinEquiv.symm k), ?_⟩
      exact ⟨ψ.trans ((Iso.boxProdCongr e₁ e₂).trans ((boxProdPiBoxProdIso F₁ F₂).trans
        (piBoxProdReindex _ finSumFinEquiv)))⟩

/-- Every finite connected nontrivial simple graph admits a decomposition as an indexed Cartesian
box product of finitely many connected Cartesian-prime simple graphs. -/
theorem exists_piBoxProd_isCartesianPrime {V : Type u} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hnontriv : Nontrivial V) :
    ∃ (r : ℕ) (_ : 0 < r) (W : Fin r → Type u) (F : ∀ i, SimpleGraph (W i)),
      (∀ i, Finite (W i)) ∧ (∀ i, (F i).Connected) ∧
      (∀ i, (F i).IsCartesianPrime) ∧ Nonempty (G ≃g piBoxProd F) :=
  exists_piBoxProd_isCartesianPrime_aux (Nat.card V) G rfl hconn hnontriv

end Existence

/-! ### 3. Sabidussi–Vizing Unique Prime Factorization -/

section Uniqueness

universe u v w

private noncomputable def coordEmb {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (x : ∀ k, V k) (i : ι) : G i ↪g piBoxProd G where
  toFun a := @Function.update ι V (Classical.decEq ι) x i a
  inj' a b h := by
    have hself := congrFun h i
    dsimp only at hself
    rwa [@Function.update_self ι V (Classical.decEq ι) i a x,
      @Function.update_self ι V (Classical.decEq ι) i b x] at hself
  map_rel_iff' {a b} := by
    change (piBoxProd G).Adj (@Function.update ι V (Classical.decEq ι) x i a)
      (@Function.update ι V (Classical.decEq ι) x i b) ↔ (G i).Adj a b
    simp only [piBoxProd_adj]
    refine ⟨?_, fun hab ↦ ⟨i, ?_, fun j hj ↦ ?_⟩⟩
    · rintro ⟨k, hk, heq⟩
      have hki : k = i := by
        by_contra hne
        rw [@Function.update_of_ne ι V (Classical.decEq ι) k i hne a x,
          @Function.update_of_ne ι V (Classical.decEq ι) k i hne b x] at hk
        exact hk.ne rfl
      subst hki
      rwa [@Function.update_self ι V (Classical.decEq ι) k a x,
        @Function.update_self ι V (Classical.decEq ι) k b x] at hk
    · rwa [@Function.update_self ι V (Classical.decEq ι) i a x,
        @Function.update_self ι V (Classical.decEq ι) i b x]
    · rw [@Function.update_of_ne ι V (Classical.decEq ι) j i hj a x,
        @Function.update_of_ne ι V (Classical.decEq ι) j i hj b x]

private lemma coordEmb_apply_self {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (x : ∀ k, V k) (i : ι) (a : V i) : coordEmb G x i a i = a :=
  @Function.update_self ι V (Classical.decEq ι) i a x

private lemma coordEmb_apply_ne {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (x : ∀ k, V k) {i j : ι} (a : V i) (hj : j ≠ i) : coordEmb G x i a j = x j :=
  @Function.update_of_ne ι V (Classical.decEq ι) j i hj a x

private lemma coordEmb_apply_self_eq {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (x : ∀ k, V k) (i : ι) : coordEmb G x i (x i) = x :=
  @Function.update_eq_self ι V (Classical.decEq ι) i x

private lemma coordEmb_idem {ι : Type*} {V : ι → Type*} (G : ∀ i, SimpleGraph (V i))
    (x : ∀ k, V k) (i : ι) (c a : V i) :
    coordEmb G (coordEmb G x i c) i a = coordEmb G x i a := by
  ext k
  by_cases hk : k = i
  · subst hk; rw [coordEmb_apply_self, coordEmb_apply_self]
  · rw [coordEmb_apply_ne _ _ _ hk, coordEmb_apply_ne _ _ _ hk, coordEmb_apply_ne _ _ _ hk]

private noncomputable def adjCoord {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} (h : (piBoxProd G).Adj x y) : ι :=
  (piBoxProd_adj.mp h).choose

private lemma adjCoord_adj {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} (h : (piBoxProd G).Adj x y) :
    (G (adjCoord h)).Adj (x (adjCoord h)) (y (adjCoord h)) :=
  (piBoxProd_adj.mp h).choose_spec.1

private lemma adjCoord_ne {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} (h : (piBoxProd G).Adj x y) {j : ι} (hj : j ≠ adjCoord h) : x j = y j :=
  (piBoxProd_adj.mp h).choose_spec.2 j hj

private lemma eq_adjCoord_of_adj {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} (h : (piBoxProd G).Adj x y) {i : ι} (hi : (G i).Adj (x i) (y i)) :
    i = adjCoord h := by
  by_contra hne
  exact hi.ne (adjCoord_ne h hne)

private lemma eq_adjCoord_of_ne {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)}
    {x y : ∀ i, V i} (h : (piBoxProd G).Adj x y) {i : ι} (hne : x i ≠ y i) :
    i = adjCoord h := by
  by_contra hne'
  exact hne (adjCoord_ne h hne')

private lemma exists_adj_of_connected_nontrivial {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] (u : V) : ∃ v : V, G.Adj u v := by
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact ⟨_, hadj⟩

private noncomputable def fiberEdgeCoord {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ k, V k) (i : ι) {a b : V i}
    (hab : (G i).Adj a b) : κ :=
  adjCoord (ψ.map_adj_iff.mpr ((coordEmb G x i).map_adj_iff.mpr hab))

private lemma fiberEdgeCoord_symm {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ k, V k) (i : ι) {a b : V i}
    (hab : (G i).Adj a b) :
    fiberEdgeCoord ψ x i hab.symm = fiberEdgeCoord ψ x i hab := by
  have h1 := ψ.map_adj_iff.mpr ((coordEmb G x i).map_adj_iff.mpr hab)
  have h2 := ψ.map_adj_iff.mpr ((coordEmb G x i).map_adj_iff.mpr hab.symm)
  exact eq_adjCoord_of_adj h1 (adjCoord_adj h2).symm

private lemma fiberEdgeCoord_coordEmb {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ k, V k) (i : ι) (c : V i) {a b : V i}
    (hab : (G i).Adj a b) :
    fiberEdgeCoord ψ (coordEmb G x i c) i hab = fiberEdgeCoord ψ x i hab := by
  simp only [fiberEdgeCoord, coordEmb_idem]

private lemma fiberEdgeCoord_eq_of_adj {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected)
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ k, V k) (i : ι) (v : V i)
    (a₀ b₀ : (G i).neighborSet v) :
    fiberEdgeCoord ψ x i a₀.property = fiberEdgeCoord ψ x i b₀.property := by
  classical
  by_contra hne
  let j₀ : κ := fiberEdgeCoord ψ x i a₀.property
  let r : ∀ u : V i, (G i).neighborSet u → (G i).neighborSet u → Prop :=
    fun _ e₁ e₂ ↦
      (fiberEdgeCoord ψ x i e₁.property = j₀) ↔ (fiberEdgeCoord ψ x i e₂.property = j₀)
  have hr_equiv : ∀ u, Equivalence (r u) :=
    fun u ↦ ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  have hr_two : ∀ u (a b c : (G i).neighborSet u), r u a b ∨ r u a c ∨ r u b c := by
    intro u a b c
    by_cases ha : fiberEdgeCoord ψ x i a.property = j₀ <;>
      by_cases hb : fiberEdgeCoord ψ x i b.property = j₀ <;>
      by_cases hc : fiberEdgeCoord ψ x i c.property = j₀ <;>
      simp [r, ha, hb, hc]
  have hr_nontriv : ∃ (u : V i) (a b : (G i).neighborSet u), ¬ r u a b :=
    ⟨v, a₀, b₀, by simp only [r, j₀, true_iff]; exact fun h ↦ hne h.symm⟩
  let F : V i → ((Σ j : κ, W j) → ℤ) :=
    fun u ⟨j, t⟩ ↦ ((H j).dist (ψ (coordEmb G x i u) j) t : ℤ)
  have hF : Function.Injective F := by
    intro u₁ u₂ heq
    have hψ : ψ (coordEmb G x i u₁) = ψ (coordEmb G x i u₂) := by
      ext j
      have hpt := congrFun heq ⟨j, ψ (coordEmb G x i u₁) j⟩
      dsimp [F] at hpt
      rw [dist_self, Nat.cast_zero] at hpt
      have hdist0 : (H j).dist (ψ (coordEmb G x i u₂) j) (ψ (coordEmb G x i u₁) j) = 0 := by
        omega
      exact ((hHconn j).dist_eq_zero_iff.mp hdist0).symm
    exact (coordEmb G x i).injective (ψ.injective hψ)
  have hr_para : ∀ (u : V i) (e₁ e₂ : (G i).neighborSet u), ¬ r u e₁ e₂ →
      ∃ (z : V i) (hx : (G i).Adj e₁.val z) (hy : (G i).Adj e₂.val z), z ≠ u ∧
        ¬ r e₁.val ⟨u, e₁.property.symm⟩ ⟨z, hx⟩ ∧
        ¬ r z ⟨e₁.val, hx.symm⟩ ⟨e₂.val, hy.symm⟩ ∧
        ¬ r e₂.val ⟨z, hy⟩ ⟨u, e₂.property.symm⟩ ∧ F u + F z = F e₁.val + F e₂.val := by
    intro u e₁ e₂ hnr
    let ja : κ := fiberEdgeCoord ψ x i e₁.property
    let jb : κ := fiberEdgeCoord ψ x i e₂.property
    have hja_jb : ja ≠ jb := fun h ↦ hnr (by simp [r, ja, jb, h])
    have he₁_adj := ψ.map_adj_iff.mpr ((coordEmb G x i).map_adj_iff.mpr e₁.property)
    have he₂_adj := ψ.map_adj_iff.mpr ((coordEmb G x i).map_adj_iff.mpr e₂.property)
    have he₁_self : (H ja).Adj (ψ (coordEmb G x i u) ja) (ψ (coordEmb G x i e₁.val) ja) :=
      adjCoord_adj he₁_adj
    have he₂_self : (H jb).Adj (ψ (coordEmb G x i u) jb) (ψ (coordEmb G x i e₂.val) jb) :=
      adjCoord_adj he₂_adj
    have he₁_ne : ∀ j, j ≠ ja → ψ (coordEmb G x i u) j = ψ (coordEmb G x i e₁.val) j :=
      fun j hj ↦ adjCoord_ne he₁_adj hj
    have he₂_ne : ∀ j, j ≠ jb → ψ (coordEmb G x i u) j = ψ (coordEmb G x i e₂.val) j :=
      fun j hj ↦ adjCoord_ne he₂_adj hj
    let w : ∀ j : κ, W j :=
      Function.update (ψ (coordEmb G x i e₁.val)) jb (ψ (coordEmb G x i e₂.val) jb)
    have hw₁ : (piBoxProd H).Adj (ψ (coordEmb G x i e₁.val)) w := by
      refine piBoxProd_adj.mpr ⟨jb, ?_, fun j hj ↦ by simp [w, hj]⟩
      dsimp only [w]
      rw [Function.update_self, ← he₁_ne jb hja_jb.symm]
      exact he₂_self
    have hw₂ : (piBoxProd H).Adj (ψ (coordEmb G x i e₂.val)) w := by
      refine piBoxProd_adj.mpr ⟨ja, ?_, fun j hj ↦ ?_⟩
      · dsimp only [w]
        rw [Function.update_of_ne hja_jb, ← he₂_ne ja hja_jb]
        exact he₁_self
      · by_cases hjb : j = jb
        · subst hjb; simp [w]
        · simp [w, hjb, (he₁_ne j hj).symm.trans (he₂_ne j hjb)]
    let z_prod : ∀ k, V k := ψ.symm w
    have hz₁_prod : (piBoxProd G).Adj (coordEmb G x i e₁.val) z_prod := by
      rw [← ψ.map_adj_iff]; simpa [z_prod] using hw₁
    have hz₂_prod : (piBoxProd G).Adj (coordEmb G x i e₂.val) z_prod := by
      rw [← ψ.map_adj_iff]; simpa [z_prod] using hw₂
    have hk₁ : adjCoord hz₁_prod = i := by
      by_contra hki
      have hzi : z_prod i = e₁.val := by
        have h := (adjCoord_ne hz₁_prod (Ne.symm hki)).symm
        rwa [coordEmb_apply_self] at h
      have hzk : z_prod (adjCoord hz₁_prod) ≠ coordEmb G x i e₂.val (adjCoord hz₁_prod) := by
        have hne_z := (adjCoord_adj hz₁_prod).ne
        rw [coordEmb_apply_ne _ _ _ hki] at hne_z ⊢
        exact hne_z.symm
      have hk₂ : adjCoord hz₂_prod = adjCoord hz₁_prod :=
        (eq_adjCoord_of_ne hz₂_prod hzk.symm).symm
      have hzi₂ : z_prod i = e₂.val := by
        have hne_i : i ≠ adjCoord hz₂_prod := hk₂ ▸ Ne.symm hki
        have h := (adjCoord_ne hz₂_prod hne_i).symm
        rwa [coordEmb_apply_self] at h
      have he_eq : e₁.val = e₂.val := hzi.symm.trans hzi₂
      have hcontr : ψ (coordEmb G x i e₁.val) ja = ψ (coordEmb G x i u) ja := by
        rw [he_eq]; exact (he₂_ne ja hja_jb).symm
      exact he₁_self.ne hcontr.symm
    have hz_fiber : coordEmb G x i (z_prod i) = z_prod := by
      ext k
      by_cases hk : k = i
      · subst hk; rw [coordEmb_apply_self]
      · have hne : k ≠ adjCoord hz₁_prod := hk₁.symm ▸ hk
        have h_adj := adjCoord_ne hz₁_prod hne
        rw [coordEmb_apply_ne _ _ _ hk] at h_adj ⊢
        exact h_adj
    let z : V i := z_prod i
    have hx : (G i).Adj e₁.val z := (coordEmb G x i).map_adj_iff.mp (hz_fiber ▸ hz₁_prod)
    have hy : (G i).Adj e₂.val z := (coordEmb G x i).map_adj_iff.mp (hz_fiber ▸ hz₂_prod)
    have hzx_coord : fiberEdgeCoord ψ x i hx = jb := by
      have hψz : ψ (coordEmb G x i z) = w := by simp [z, hz_fiber, z_prod]
      have hadj : (H jb).Adj (ψ (coordEmb G x i e₁.val) jb) (ψ (coordEmb G x i z) jb) := by
        dsimp only [w] at hψz
        rw [hψz, Function.update_self, ← he₁_ne jb hja_jb.symm]
        exact he₂_self
      exact (eq_adjCoord_of_adj _ hadj).symm
    have hzy_coord : fiberEdgeCoord ψ x i hy = ja := by
      have hψz : ψ (coordEmb G x i z) = w := by simp [z, hz_fiber, z_prod]
      have hadj : (H ja).Adj (ψ (coordEmb G x i e₂.val) ja) (ψ (coordEmb G x i z) ja) := by
        dsimp only [w] at hψz
        rw [hψz, Function.update_of_ne hja_jb, ← he₂_ne ja hja_jb]
        exact he₁_self
      exact (eq_adjCoord_of_adj _ hadj).symm
    have hzne : z ≠ u := by
      intro hzu
      have hψeq : ψ (coordEmb G x i z) jb = ψ (coordEmb G x i u) jb := by rw [hzu]
      have hψw : ψ (coordEmb G x i z) jb = ψ (coordEmb G x i e₂.val) jb := by
        rw [hz_fiber]; simp [z_prod, w]
      exact he₂_self.ne (hψeq.symm.trans hψw)
    have hnr_opp : ¬ (jb = j₀ ↔ ja = j₀) := fun h ↦ hnr (by simpa [r, ja, jb] using h.symm)
    have h1a :
        fiberEdgeCoord ψ x i (⟨u, e₁.property.symm⟩ : (G i).neighborSet e₁.val).property = ja :=
      fiberEdgeCoord_symm ψ x i e₁.property
    have h1b : fiberEdgeCoord ψ x i (⟨z, hx⟩ : (G i).neighborSet e₁.val).property = jb :=
      hzx_coord
    have h2a : fiberEdgeCoord ψ x i (⟨e₁.val, hx.symm⟩ : (G i).neighborSet z).property = jb :=
      (fiberEdgeCoord_symm ψ x i hx).trans hzx_coord
    have h2b : fiberEdgeCoord ψ x i (⟨e₂.val, hy.symm⟩ : (G i).neighborSet z).property = ja :=
      (fiberEdgeCoord_symm ψ x i hy).trans hzy_coord
    have h3a : fiberEdgeCoord ψ x i (⟨z, hy⟩ : (G i).neighborSet e₂.val).property = ja :=
      hzy_coord
    have h3b :
        fiberEdgeCoord ψ x i (⟨u, e₂.property.symm⟩ : (G i).neighborSet e₂.val).property = jb :=
      fiberEdgeCoord_symm ψ x i e₂.property
    refine ⟨z, hx, hy, hzne, ?_, ?_, ?_, ?_⟩
    · dsimp only [r]; rw [h1a, h1b]; exact hnr
    · dsimp only [r]; rw [h2a, h2b]; exact hnr_opp
    · dsimp only [r]; rw [h3a, h3b]; exact hnr
    · ext ⟨j, t⟩
      dsimp [F]
      have hψz : ψ (coordEmb G x i z) = w := by simp [z, hz_fiber, z_prod]
      by_cases hja : j = ja
      · subst hja
        have h1 : ψ (coordEmb G x i u) ja = ψ (coordEmb G x i e₂.val) ja := he₂_ne ja hja_jb
        have h2 : ψ (coordEmb G x i z) ja = ψ (coordEmb G x i e₁.val) ja := by
          rw [hψz]; simp [w, hja_jb]
        rw [h1, h2, add_comm]
      · by_cases hjb : j = jb
        · subst hjb
          have h1 : ψ (coordEmb G x i u) jb = ψ (coordEmb G x i e₁.val) jb :=
            he₁_ne jb hja_jb.symm
          have h2 : ψ (coordEmb G x i z) jb = ψ (coordEmb G x i e₂.val) jb := by
            rw [hψz]; simp [w]
          rw [h1, h2]
        · have h1 : ψ (coordEmb G x i u) j = ψ (coordEmb G x i e₁.val) j := he₁_ne j hja
          have h2 : ψ (coordEmb G x i u) j = ψ (coordEmb G x i e₂.val) j := he₂_ne j hjb
          have h3 : ψ (coordEmb G x i z) j = ψ (coordEmb G x i e₁.val) j := by
            rw [hψz]; simp [w, hjb]
          rw [← h1, ← h2, h3, ← h1]
  exact not_isCartesianPrime_of_affineParallelogram (hGconn i) r hr_equiv hr_two hr_nontriv
    F hF hr_para (hG i)

private noncomputable def fiberDir {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H)
    (x : ∀ k, V k) (i : ι) : κ :=
  have _ : Nontrivial (V i) := (hG i).nontrivial
  fiberEdgeCoord ψ x i (exists_adj_of_connected_nontrivial (hGconn i) (x i)).choose_spec

private lemma fiberEdgeCoord_eq_fiberDir {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected)
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ k, V k) (i : ι) {a b : V i}
    (hab : (G i).Adj a b) :
    fiberEdgeCoord ψ x i hab = fiberDir hGconn hG ψ x i := by
  have _ : Nontrivial (V i) := (hG i).nontrivial
  have hmain : ∀ {u v : V i} (w : (G i).Walk u v) {u' : V i} (hu : (G i).Adj u u')
      {v' : V i} (hv : (G i).Adj v v'),
      fiberEdgeCoord ψ x i hu = fiberEdgeCoord ψ x i hv := by
    intro u v w
    induction w with
    | nil =>
      intro u' hu v' hv
      exact fiberEdgeCoord_eq_of_adj hGconn hG hHconn ψ x i _ ⟨u', hu⟩ ⟨v', hv⟩
    | @cons u m v hum _ ih =>
      intro u' hu v' hv
      have h1 := fiberEdgeCoord_eq_of_adj hGconn hG hHconn ψ x i u ⟨u', hu⟩ ⟨m, hum⟩
      have h2 := ih hum.symm hv
      exact h1.trans ((fiberEdgeCoord_symm ψ x i hum).symm.trans h2)
  obtain ⟨w⟩ := (hGconn i) a (x i)
  exact hmain w hab (exists_adj_of_connected_nontrivial (hGconn i) (x i)).choose_spec

private lemma psi_coordEmb_eq_of_ne {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected)
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ k, V k) (i : ι) (a : V i)
    {j : κ} (hj : j ≠ fiberDir hGconn hG ψ x i) :
    ψ (coordEmb G x i a) j = ψ x j := by
  have hwalk : ∀ {u v : V i} (w : (G i).Walk u v),
      ψ (coordEmb G x i u) j = ψ (coordEmb G x i v) j := by
    intro u v w
    induction w with
    | nil => rfl
    | @cons u c v huc _ ih =>
      have hadj := ψ.map_adj_iff.mpr ((coordEmb G x i).map_adj_iff.mpr huc)
      have hcoord : adjCoord hadj = fiberDir hGconn hG ψ x i :=
        fiberEdgeCoord_eq_fiberDir hGconn hG hHconn ψ x i huc
      exact (adjCoord_ne hadj (hcoord ▸ hj)).trans ih
  obtain ⟨w⟩ := (hGconn i) a (x i)
  simpa [coordEmb_apply_self_eq] using hwalk w

private lemma fiberDir_coordEmb {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected)
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ k, V k) (i : ι) (c : V i) :
    fiberDir hGconn hG ψ (coordEmb G x i c) i = fiberDir hGconn hG ψ x i := by
  have _ : Nontrivial (V i) := (hG i).nontrivial
  obtain ⟨d, hcd⟩ := exists_adj_of_connected_nontrivial (hGconn i) c
  rw [← fiberEdgeCoord_eq_fiberDir hGconn hG hHconn ψ (coordEmb G x i c) i hcd,
    fiberEdgeCoord_coordEmb, fiberEdgeCoord_eq_fiberDir hGconn hG hHconn ψ x i hcd]

private lemma fiberDir_symm_fiberDir {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ k, V k) (i : ι) :
    fiberDir hHconn hH ψ.symm (ψ x) (fiberDir hGconn hG ψ x i) = i := by
  have _ : Nontrivial (V i) := (hG i).nontrivial
  obtain ⟨y, hxy⟩ := exists_adj_of_connected_nontrivial (hGconn i) (x i)
  let j : κ := fiberDir hGconn hG ψ x i
  have hadj : (piBoxProd H).Adj (ψ x) (ψ (coordEmb G x i y)) := by
    rw [ψ.map_adj_iff]
    have h := (coordEmb G x i).map_adj_iff.mpr hxy
    conv_lhs at h => rw [coordEmb_apply_self_eq]
    exact h
  have hcoord : adjCoord hadj = j := by
    have h1 := fiberEdgeCoord_eq_fiberDir hGconn hG hHconn ψ x i hxy
    simpa [fiberEdgeCoord, coordEmb_apply_self_eq] using h1
  have hψy : ψ (coordEmb G x i y) = coordEmb H (ψ x) j (ψ (coordEmb G x i y) j) := by
    ext k
    by_cases hk : k = j
    · subst hk; rw [coordEmb_apply_self]
    · rw [coordEmb_apply_ne _ _ _ hk, psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x i y hk]
  have hadj_H : (H j).Adj (ψ x j) (ψ (coordEmb G x i y) j) :=
    hcoord ▸ adjCoord_adj hadj
  have hback : adjCoord (ψ.symm.map_adj_iff.mpr ((coordEmb H (ψ x) j).map_adj_iff.mpr hadj_H)) =
      fiberDir hHconn hH ψ.symm (ψ x) j :=
    fiberEdgeCoord_eq_fiberDir hHconn hH hGconn ψ.symm (ψ x) j hadj_H
  have h_eq : ψ.symm (coordEmb H (ψ x) j (ψ x j)) = x := by simp [coordEmb_apply_self_eq]
  have h_eq' : ψ.symm (coordEmb H (ψ x) j (ψ (coordEmb G x i y) j)) = coordEmb G x i y := by
    rw [← hψy, ψ.symm_apply_apply]
  have hadj_G : (piBoxProd G).Adj (ψ.symm (coordEmb H (ψ x) j (ψ x j)))
      (ψ.symm (coordEmb H (ψ x) j (ψ (coordEmb G x i y) j))) :=
    ψ.symm.map_adj_iff.mpr ((coordEmb H (ψ x) j).map_adj_iff.mpr hadj_H)
  have hi_adj : (G i).Adj ((ψ.symm (coordEmb H (ψ x) j (ψ x j))) i)
      ((ψ.symm (coordEmb H (ψ x) j (ψ (coordEmb G x i y) j))) i) := by
    rw [h_eq, h_eq', coordEmb_apply_self]
    exact hxy
  exact ((eq_adjCoord_of_adj hadj_G hi_adj).trans hback).symm

private noncomputable def fiberDirEquiv {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ k, V k) : ι ≃ κ where
  toFun := fiberDir hGconn hG ψ x
  invFun := fiberDir hHconn hH ψ.symm (ψ x)
  left_inv := fiberDir_symm_fiberDir hGconn hG hHconn hH ψ x
  right_inv j := by
    have h := fiberDir_symm_fiberDir hHconn hH hGconn hG ψ.symm (ψ x) j
    simpa using h

private lemma fiberDir_step {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) {x x' : ∀ m, V m} (hxx' : (piBoxProd G).Adj x x') (i : ι) :
    fiberDir hGconn hG ψ x' i = fiberDir hGconn hG ψ x i ∧
      (adjCoord hxx' ≠ i →
        ψ x' (fiberDir hGconn hG ψ x i) = ψ x (fiberDir hGconn hG ψ x i)) := by
  let k : ι := adjCoord hxx'
  by_cases hki : k = i
  · have hx' : x' = coordEmb G x i (x' i) := by
      ext m
      by_cases hm : m = i
      · subst hm; rw [coordEmb_apply_self]
      · have hmk : m ≠ k := hki.symm ▸ hm
        rw [coordEmb_apply_ne _ _ _ hm]
        exact (adjCoord_ne hxx' hmk).symm
    refine ⟨?_, fun hne ↦ absurd hki hne⟩
    rw [hx', fiberDir_coordEmb hGconn hG hHconn ψ x i (x' i)]
  · have hki' : i ≠ k := Ne.symm hki
    have h_xk_adj : (G k).Adj (x k) (x' k) := adjCoord_adj hxx'
    have h_xi_eq : x' i = x i := (adjCoord_ne hxx' hki').symm
    have _ : Nontrivial (V i) := (hG i).nontrivial
    obtain ⟨b, hab⟩ := exists_adj_of_connected_nontrivial (hGconn i) (x i)
    let x₁ : ∀ m, V m := coordEmb G x i b
    let x'₁ : ∀ m, V m := coordEmb G x' i b
    let ji : κ := fiberDir hGconn hG ψ x i
    let jk : κ := fiberDir hGconn hG ψ x k
    let ji' : κ := fiberDir hGconn hG ψ x' i
    let jk' : κ := fiberDir hGconn hG ψ x₁ k
    have hji_jk : ji ≠ jk := fun h ↦ hki' ((fiberDirEquiv hGconn hG hHconn hH ψ x).injective h)
    have hx_x₁ : (piBoxProd G).Adj x x₁ := by
      rw [← coordEmb_apply_self_eq G x i]
      exact (coordEmb G x i).map_adj_iff.mpr hab
    have hx'_x'₁ : (piBoxProd G).Adj x' x'₁ := by
      rw [← coordEmb_apply_self_eq G x' i]
      exact (coordEmb G x' i).map_adj_iff.mpr (h_xi_eq.symm ▸ hab)
    have hx₁_x'₁ : (piBoxProd G).Adj x₁ x'₁ := by
      refine piBoxProd_adj.mpr ⟨k, ?_, fun m hm ↦ ?_⟩
      · dsimp [x₁, x'₁]
        rw [coordEmb_apply_ne _ _ _ hki, coordEmb_apply_ne _ _ _ hki]
        exact h_xk_adj
      · by_cases hmi : m = i
        · subst hmi; dsimp [x₁, x'₁]; rw [coordEmb_apply_self, coordEmb_apply_self]
        · dsimp [x₁, x'₁]
          rw [coordEmb_apply_ne _ _ _ hmi, coordEmb_apply_ne _ _ _ hmi]
          exact adjCoord_ne hxx' hm
    have hψx_x₁ : ∀ j, j ≠ ji → ψ x j = ψ x₁ j :=
      fun j hj ↦ (psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x i b hj).symm
    have hψx'_x'₁ : ∀ j, j ≠ ji' → ψ x' j = ψ x'₁ j :=
      fun j hj ↦ (psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x' i b hj).symm
    have hψx_x' : ∀ j, j ≠ jk → ψ x j = ψ x' j := fun j hj ↦ by
      have hxk : x' = coordEmb G x k (x' k) := by
        ext m; by_cases hm : m = k
        · subst hm; rw [coordEmb_apply_self]
        · rw [coordEmb_apply_ne _ _ _ hm]
          exact (adjCoord_ne hxx' hm).symm
      rw [hxk]; exact (psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x k (x' k) hj).symm
    have hψx₁_x'₁ : ∀ j, j ≠ jk' → ψ x₁ j = ψ x'₁ j := fun j hj ↦ by
      have hk_eq : k = adjCoord hx₁_x'₁ := by
        refine eq_adjCoord_of_ne hx₁_x'₁ ?_
        dsimp [x₁, x'₁]
        rw [coordEmb_apply_ne _ _ _ hki, coordEmb_apply_ne _ _ _ hki]
        exact h_xk_adj.ne
      have hx'₁k : x'₁ = coordEmb G x₁ k (x'₁ k) := by
        ext m; by_cases hm : m = k
        · subst hm; rw [coordEmb_apply_self]
        · rw [coordEmb_apply_ne _ _ _ hm]
          exact (adjCoord_ne hx₁_x'₁ (hk_eq ▸ hm)).symm
      rw [hx'₁k]; exact (psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x₁ k (x'₁ k) hj).symm
    have hji_ne_x₁ : ψ x ji ≠ ψ x₁ ji := by
      intro heq
      have hfull : ψ x = ψ x₁ := funext fun j ↦ by
        by_cases hj : j = ji
        · subst hj; exact heq
        · exact hψx_x₁ j hj
      exact hx_x₁.ne (ψ.injective hfull)
    have hjk_ne_x' : ψ x jk ≠ ψ x' jk := by
      intro heq
      have hfull : ψ x = ψ x' := funext fun j ↦ by
        by_cases hj : j = jk
        · subst hj; exact heq
        · exact hψx_x' j hj
      exact hxx'.ne (ψ.injective hfull)
    have hji_jk' : ji ≠ jk' := by
      intro h_eq
      have hx_x'₁ : ∀ j, j ≠ ji → ψ x j = ψ x'₁ j :=
        fun j hj ↦ (hψx_x₁ j hj).trans (hψx₁_x'₁ j (h_eq ▸ hj))
      have hji'_jk : ji' = jk := by
        by_contra hne
        exact hjk_ne_x' ((hx_x'₁ jk hji_jk.symm).trans (hψx'_x'₁ jk (Ne.symm hne)).symm)
      have hfull : ψ x = ψ x'₁ := funext fun j ↦ by
        by_cases hj : j = ji
        · subst hj
          exact (hψx_x' ji hji_jk).trans (hψx'_x'₁ ji (hji'_jk ▸ hji_jk))
        · exact hx_x'₁ j hj
      have hx_eq : x = x'₁ := ψ.injective hfull
      have hbi : x i = b := by
        have := congrFun hx_eq i
        dsimp [x'₁] at this
        rwa [coordEmb_apply_self] at this
      exact hab.ne hbi
    have hji'_eq : ji' = ji := by
      by_contra hne
      have h1 : ψ x ji = ψ x' ji := hψx_x' ji hji_jk
      have h2 : ψ x' ji = ψ x'₁ ji := hψx'_x'₁ ji (Ne.symm hne)
      have h3 : ψ x₁ ji = ψ x'₁ ji := hψx₁_x'₁ ji hji_jk'
      exact hji_ne_x₁ (h1.trans (h2.trans h3.symm))
    exact ⟨hji'_eq, fun _ ↦ (hψx_x' ji hji_jk).symm⟩

private lemma fiberDir_eq_of_walk {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) {x y : ∀ m, V m} (p : (piBoxProd G).Walk x y) (i : ι) :
    fiberDir hGconn hG ψ y i = fiberDir hGconn hG ψ x i := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => rw [ih, (fiberDir_step hGconn hG hHconn hH ψ hadj i).1]

private lemma fiberDir_const {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [Finite ι] [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) (x y : ∀ m, V m) (i : ι) :
    fiberDir hGconn hG ψ y i = fiberDir hGconn hG ψ x i := by
  obtain ⟨p⟩ := Connected.piBoxProd hGconn x y
  exact fiberDir_eq_of_walk hGconn hG hHconn hH ψ p i

private lemma psi_eq_of_eq_at {ι κ : Type*} {V : ι → Type u} {W : κ → Type v}
    [Finite ι] [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) (x₀ : ∀ m, V m) (i : ι) :
    ∀ {x y : ∀ m, V m},
      x i = y i → ψ x (fiberDir hGconn hG ψ x₀ i) = ψ y (fiberDir hGconn hG ψ x₀ i) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let s₀ : Finset ι := Finset.univ.erase i
  suffices ∀ (s : Finset ι), i ∉ s → ∀ (x y : ∀ m, V m), (∀ m, m ∉ s → x m = y m) →
      ψ x (fiberDir hGconn hG ψ x₀ i) = ψ y (fiberDir hGconn hG ψ x₀ i) by
    intro x y hxy
    refine this s₀ (Finset.notMem_erase i Finset.univ) x y fun m hm ↦ ?_
    have hmi : m = i := by
      by_contra hne
      exact hm (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m⟩)
    subst hmi; exact hxy
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ x y hagree
    have hxy : x = y := funext fun m ↦ hagree m (Finset.notMem_empty m)
    subst hxy; rfl
  | @insert k s _ ih =>
    intro hi_not x y hagree
    have hki : k ≠ i := fun h ↦ hi_not (h ▸ Finset.mem_insert_self k s)
    let z : ∀ m, V m := coordEmb G x k (y k)
    have hwalk : ∀ {a c : V k} (w : (G k).Walk a c),
        ψ (coordEmb G x k a) (fiberDir hGconn hG ψ x₀ i) =
          ψ (coordEmb G x k c) (fiberDir hGconn hG ψ x₀ i) := by
      intro a c w
      induction w with
      | nil => rfl
      | @cons a d c had _ ihw =>
        have hadj : (piBoxProd G).Adj (coordEmb G x k a) (coordEmb G x k d) :=
          (coordEmb G x k).map_adj_iff.mpr had
        have hc_eq : adjCoord hadj = k := by
          refine (eq_adjCoord_of_ne hadj ?_).symm
          rw [coordEmb_apply_self, coordEmb_apply_self]
          exact had.ne
        have hstep := (fiberDir_step hGconn hG hHconn hH ψ hadj i).2 (hc_eq.symm ▸ hki)
        rw [fiberDir_const hGconn hG hHconn hH ψ x₀ (coordEmb G x k a) i] at hstep
        exact hstep.symm.trans ihw
    have hxz : ψ x (fiberDir hGconn hG ψ x₀ i) = ψ z (fiberDir hGconn hG ψ x₀ i) := by
      obtain ⟨w⟩ := (hGconn k) (x k) (y k)
      simpa [coordEmb_apply_self_eq, z] using hwalk w
    have hzy : ψ z (fiberDir hGconn hG ψ x₀ i) = ψ y (fiberDir hGconn hG ψ x₀ i) := by
      refine ih (fun h ↦ hi_not (Finset.mem_insert_of_mem h)) z y fun m hm ↦ ?_
      by_cases hmk : m = k
      · subst hmk; dsimp [z]; rw [coordEmb_apply_self]
      · dsimp [z]; rw [coordEmb_apply_ne _ _ _ hmk]; exact hagree m (by simp [hmk, hm])
    exact hxz.trans hzy

/-- **Sabidussi–Vizing Unique Prime Factorization Theorem (Coordinate Form)**:
every graph isomorphism between finite Cartesian box products of finite connected Cartesian-prime
graphs induces a unique index equivalence `π : ι ≃ κ` and a compatible family of factor
isomorphisms `σ i : G i ≃g H (π i)` acting coordinatewise. -/
theorem existsUnique_coordEquiv_of_piBoxProd_iso
    {ι κ : Type*} [Finite ι]
    {V : ι → Type u} {W : κ → Type v} [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) :
    ∃! π : ι ≃ κ, ∃ σ : ∀ i, G i ≃g H (π i), ∀ x i, ψ x (π i) = σ i (x i) := by
  classical
  let x₀ : ∀ m, V m := fun m ↦ Classical.choice (hGconn m).nonempty
  let π : ι ≃ κ := fiberDirEquiv hGconn hG hHconn hH ψ x₀
  let σ_fun : ∀ i, V i → W (π i) := fun i a ↦ ψ (coordEmb G x₀ i a) (π i)
  have hcoord_eq : ∀ x i, ψ x (π i) = σ_fun i (x i) := by
    intro x i
    exact psi_eq_of_eq_at hGconn hG hHconn hH ψ x₀ i (coordEmb_apply_self G x₀ i (x i)).symm
  have hσ_bij : ∀ i, Function.Bijective (σ_fun i) := by
    intro i
    refine ⟨fun a b hab ↦ ?_, fun t ↦ ?_⟩
    · have hψ : ψ (coordEmb G x₀ i a) = ψ (coordEmb G x₀ i b) := by
        ext j
        by_cases hj : j = π i
        · subst hj; exact hab
        · exact (psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x₀ i a hj).trans
            (psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x₀ i b hj).symm
      exact (coordEmb G x₀ i).injective (ψ.injective hψ)
    · let y : ∀ j, W j := Function.update (ψ x₀) (π i) t
      refine ⟨(ψ.symm y) i, ?_⟩
      rw [← hcoord_eq (ψ.symm y) i, ψ.apply_symm_apply]
      simp [y]
  let σ : ∀ i, G i ≃g H (π i) := fun i ↦
    { toEquiv := Equiv.ofBijective (σ_fun i) (hσ_bij i)
      map_rel_iff' {a b} := by
        have h1 : (G i).Adj a b ↔
            (piBoxProd H).Adj (ψ (coordEmb G x₀ i a)) (ψ (coordEmb G x₀ i b)) := by
          rw [ψ.map_adj_iff, (coordEmb G x₀ i).map_adj_iff]
        rw [h1, piBoxProd_adj]
        constructor
        · intro hadj
          refine ⟨π i, hadj, fun j hj ↦ ?_⟩
          exact (psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x₀ i a hj).trans
            (psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x₀ i b hj).symm
        · rintro ⟨j, hj, _⟩
          have hji : j = π i := by
            by_contra hne
            exact hj.ne ((psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x₀ i a hne).trans
              (psi_coordEmb_eq_of_ne hGconn hG hHconn ψ x₀ i b hne).symm)
          subst hji
          exact hj }
  refine ⟨π, ⟨σ, hcoord_eq⟩, fun π' ⟨σ', hσ'⟩ ↦ ?_⟩
  ext i
  by_contra hne
  have _ : Nontrivial (V i) := (hG i).nontrivial
  obtain ⟨b, hbi⟩ := exists_ne (x₀ i)
  let x' : ∀ m, V m := coordEmb G x₀ i b
  let k : ι := π.symm (π' i)
  have hki : k ≠ i := fun hk ↦ hne (by simpa [k] using congrArg π hk)
  have h_lhs : ψ x' (π' i) = σ' i b := by
    rw [hσ' x' i]; dsimp [x']; rw [coordEmb_apply_self]
  have h_eq_k : ψ x' (π k) = ψ x₀ (π k) := by
    calc ψ x' (π k) = σ k (x' k) := hcoord_eq x' k
      _ = σ k (x₀ k) := by dsimp [x']; rw [coordEmb_apply_ne _ _ _ hki]
      _ = ψ x₀ (π k) := (hcoord_eq x₀ k).symm
  have h_eq_pi' : ψ x' (π' i) = ψ x₀ (π' i) := by
    rw [← π.apply_symm_apply (π' i)]
    exact h_eq_k
  have h_rhs : ψ x' (π' i) = σ' i (x₀ i) := h_eq_pi'.trans (hσ' x₀ i)
  exact hbi ((σ' i).injective (h_lhs.symm.trans h_rhs))

/-- The canonical coordinate-permutation equivalence `ι ≃ κ` induced by an isomorphism
`ψ : piBoxProd G ≃g piBoxProd H` between finite Cartesian box products of finite connected
Cartesian-prime simple graphs. -/
noncomputable def coordEquiv
    {ι κ : Type*} [Finite ι]
    {V : ι → Type u} {W : κ → Type v} [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) : ι ≃ κ :=
  (existsUnique_coordEquiv_of_piBoxProd_iso hGconn hG hHconn hH ψ).choose

/-- Uniqueness characterization of `SimpleGraph.coordEquiv`: any index equivalence `π` admitting a
family of factor isomorphisms matching `ψ` coordinatewise equals
`coordEquiv hGconn hG hHconn hH ψ`. -/
theorem eq_coordEquiv_of_exists_factorIso
    {ι κ : Type*} [Finite ι]
    {V : ι → Type u} {W : κ → Type v} [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) {π : ι ≃ κ}
    (hπ : ∃ σ : ∀ i, G i ≃g H (π i), ∀ x i, ψ x (π i) = σ i (x i)) :
    π = coordEquiv hGconn hG hHconn hH ψ :=
  (existsUnique_coordEquiv_of_piBoxProd_iso hGconn hG hHconn hH ψ).choose_spec.2 π hπ

/-- The canonical family of factor graph isomorphisms
`G i ≃g H (coordEquiv hGconn hG hHconn hH ψ i)` induced by `ψ : piBoxProd G ≃g piBoxProd H`. -/
noncomputable def factorIso
    {ι κ : Type*} [Finite ι]
    {V : ι → Type u} {W : κ → Type v} [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) :
    ∀ i : ι, G i ≃g H (coordEquiv hGconn hG hHconn hH ψ i) :=
  (existsUnique_coordEquiv_of_piBoxProd_iso hGconn hG hHconn hH ψ).choose_spec.1.choose

/-- Coordinatewise action of `ψ : piBoxProd G ≃g piBoxProd H` via `SimpleGraph.coordEquiv` and
`SimpleGraph.factorIso`. -/
theorem piBoxProd_apply_coordEquiv
    {ι κ : Type*} [Finite ι]
    {V : ι → Type u} {W : κ → Type v} [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) (x : ∀ i, V i) (i : ι) :
    ψ x (coordEquiv hGconn hG hHconn hH ψ i) = factorIso hGconn hG hHconn hH ψ i (x i) :=
  (existsUnique_coordEquiv_of_piBoxProd_iso hGconn hG hHconn hH ψ).choose_spec.1.choose_spec x i

/-- Functoriality on identity: `coordEquiv` of `Iso.refl` is `Equiv.refl`. -/
@[simp]
theorem coordEquiv_refl
    {ι : Type*} [Finite ι] {V : ι → Type u} [∀ i, Finite (V i)]
    {G : ∀ i, SimpleGraph (V i)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime) :
    coordEquiv hGconn hG hGconn hG (Iso.refl : piBoxProd G ≃g piBoxProd G) = Equiv.refl ι :=
  (eq_coordEquiv_of_exists_factorIso hGconn hG hGconn hG Iso.refl
    ⟨fun _ ↦ Iso.refl, fun _ _ ↦ rfl⟩).symm

private def graphIsoCongrRight {κ : Type*} {V : κ → Type v} {H : ∀ j, SimpleGraph (V j)}
    {j k : κ} (h : j = k) {U : Type u} {G : SimpleGraph U} (e : H j ≃g G) : H k ≃g G :=
  h ▸ e

private lemma graphIsoCongrRight_apply_pi {κ : Type*} {V : κ → Type v} {H : ∀ j, SimpleGraph (V j)}
    {j k : κ} (h : j = k) {U : Type u} {G : SimpleGraph U} (e : H j ≃g G) (y : ∀ m, V m) :
    graphIsoCongrRight h e (y k) = e (y j) := by
  subst h; rfl

/-- Functoriality on inverses: `coordEquiv` of `ψ.symm` is
`(coordEquiv hGconn hG hHconn hH ψ).symm`. -/
@[simp]
theorem coordEquiv_symm
    {ι κ : Type*} [Finite ι] [Finite κ]
    {V : ι → Type u} {W : κ → Type v} [∀ i, Finite (V i)] [∀ j, Finite (W j)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) :
    coordEquiv hHconn hH hGconn hG ψ.symm = (coordEquiv hGconn hG hHconn hH ψ).symm := by
  let π := coordEquiv hGconn hG hHconn hH ψ
  let σ := factorIso hGconn hG hHconn hH ψ
  refine (eq_coordEquiv_of_exists_factorIso hHconn hH hGconn hG ψ.symm
    ⟨fun j ↦ graphIsoCongrRight (π.apply_symm_apply j) (σ (π.symm j)).symm, fun y j ↦ ?_⟩).symm
  rw [graphIsoCongrRight_apply_pi (π.apply_symm_apply j) (σ (π.symm j)).symm y]
  have hy := piBoxProd_apply_coordEquiv hGconn hG hHconn hH ψ (ψ.symm y) (π.symm j)
  change ψ (ψ.symm y) (π (π.symm j)) = σ (π.symm j) (ψ.symm y (π.symm j)) at hy
  rw [ψ.apply_symm_apply] at hy
  exact (σ (π.symm j)).eq_symm_apply.mpr hy.symm

/-- Functoriality on composition: `coordEquiv` preserves isomorphism composition. -/
theorem coordEquiv_trans
    {ι κ μ : Type*} [Finite ι] [Finite κ]
    {V : ι → Type u} {W : κ → Type v} {X : μ → Type w}
    [∀ i, Finite (V i)] [∀ j, Finite (W j)] [∀ k, Finite (X k)]
    {G : ∀ i, SimpleGraph (V i)} {H : ∀ j, SimpleGraph (W j)} {K : ∀ k, SimpleGraph (X k)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (hHconn : ∀ j, (H j).Connected) (hH : ∀ j, (H j).IsCartesianPrime)
    (hKconn : ∀ k, (K k).Connected) (hK : ∀ k, (K k).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd H) (φ : piBoxProd H ≃g piBoxProd K) :
    coordEquiv hGconn hG hKconn hK (ψ.trans φ) =
      (coordEquiv hGconn hG hHconn hH ψ).trans (coordEquiv hHconn hH hKconn hK φ) := by
  refine (eq_coordEquiv_of_exists_factorIso hGconn hG hKconn hK (ψ.trans φ)
    ⟨fun i ↦ (factorIso hGconn hG hHconn hH ψ i).trans
        (factorIso hHconn hH hKconn hK φ (coordEquiv hGconn hG hHconn hH ψ i)),
      fun x i ↦ ?_⟩).symm
  simp only [Equiv.trans_apply, RelIso.trans_apply]
  rw [piBoxProd_apply_coordEquiv hHconn hH hKconn hK φ (ψ x) (coordEquiv hGconn hG hHconn hH ψ i),
    piBoxProd_apply_coordEquiv hGconn hG hHconn hH ψ x i]
  exact (RelIso.trans_apply _ _ _).symm

/-- The group homomorphism `(piBoxProd G ≃g piBoxProd G) →* Equiv.Perm ι` sending an
automorphism of a finite Cartesian box product of finite connected Cartesian-prime graphs to the
induced permutation of coordinate indices. -/
noncomputable def boxProdCoordPermHom
    {ι : Type*} [Finite ι] {V : ι → Type u} [∀ i, Finite (V i)]
    {G : ∀ i, SimpleGraph (V i)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime) :
    (piBoxProd G ≃g piBoxProd G) →* Equiv.Perm ι where
  toFun ψ := coordEquiv hGconn hG hGconn hG ψ
  map_one' := coordEquiv_refl hGconn hG
  map_mul' f g := by
    change coordEquiv hGconn hG hGconn hG (g.trans f) =
      (coordEquiv hGconn hG hGconn hG g).trans (coordEquiv hGconn hG hGconn hG f)
    exact coordEquiv_trans hGconn hG hGconn hG hGconn hG g f

@[simp, grind =]
lemma boxProdCoordPermHom_apply
    {ι : Type*} [Finite ι] {V : ι → Type u} [∀ i, Finite (V i)]
    {G : ∀ i, SimpleGraph (V i)}
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (ψ : piBoxProd G ≃g piBoxProd G) :
    boxProdCoordPermHom hGconn hG ψ = coordEquiv hGconn hG hGconn hG ψ := by
  dsimp [boxProdCoordPermHom]

end Uniqueness

/-! ### 4. Subproduct Refinement -/

section SubproductRefinement

universe u v w

private def uliftIso {V : Type u} (G : SimpleGraph V) :
    G ≃g G.comap (ULift.down : ULift.{v, u} V → V) where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **Subproduct Refinement**: Given finite connected nontrivial simple graphs `A` and `B`, a
family `G` of finite connected Cartesian-prime simple graphs indexed by `ι`, and a graph
isomorphism `ψ : A □ B ≃g piBoxProd G`, there exist a nonempty proper subset `J : Set ι`
(`J.Nonempty ∧ Jᶜ.Nonempty`) and graph isomorphisms `eA : A ≃g piBoxProd (fun i : J ↦ G i)` and
`eB : B ≃g piBoxProd (fun i : (Jᶜ : Set ι) ↦ G i)` matching `ψ` coordinatewise. -/
theorem exists_subset_iso_of_boxProd_iso_piBoxProd
    {α : Type u} {β : Type v} {ι : Type*} {V : ι → Type w}
    [Finite α] [Finite β] [∀ i, Finite (V i)]
    {A : SimpleGraph α} {B : SimpleGraph β} {G : ∀ i, SimpleGraph (V i)}
    (hAconn : A.Connected) (hAnontriv : Nontrivial α)
    (hBconn : B.Connected) (hBnontriv : Nontrivial β)
    (hGconn : ∀ i, (G i).Connected) (hG : ∀ i, (G i).IsCartesianPrime)
    (ψ : A □ B ≃g piBoxProd G) :
    ∃ (J : Set ι), J.Nonempty ∧ Jᶜ.Nonempty ∧
      ∃ (eA : A ≃g piBoxProd (fun i : J ↦ G i))
        (eB : B ≃g piBoxProd (fun i : (Jᶜ : Set ι) ↦ G i)),
        (∀ (a : α) (b : β) (i : J), ψ (a, b) i = eA a i) ∧
        (∀ (a : α) (b : β) (j : (Jᶜ : Set ι)), ψ (a, b) j = eB b j) := by
  classical
  obtain ⟨r₁, hr₁, W₁, F₁, hW₁_fin, hF₁_conn, hF₁_prime, ⟨isoA⟩⟩ :=
    exists_piBoxProd_isCartesianPrime A hAconn hAnontriv
  obtain ⟨r₂, hr₂, W₂, F₂, hW₂_fin, hF₂_conn, hF₂_prime, ⟨isoB⟩⟩ :=
    exists_piBoxProd_isCartesianPrime B hBconn hBnontriv
  let W₁' : Fin r₁ → Type (max u v) := fun p ↦ ULift.{v, u} (W₁ p)
  let F₁' : ∀ p, SimpleGraph (W₁' p) := fun p ↦ (F₁ p).comap ULift.down
  let W₂' : Fin r₂ → Type (max u v) := fun q ↦ ULift.{u, v} (W₂ q)
  let F₂' : ∀ q, SimpleGraph (W₂' q) := fun q ↦ (F₂ q).comap ULift.down
  let isoA' : A ≃g piBoxProd F₁' := isoA.trans (piBoxProdMap fun p ↦ uliftIso (F₁ p))
  let isoB' : B ≃g piBoxProd F₂' := isoB.trans (piBoxProdMap fun q ↦ uliftIso (F₂ q))
  let isoAB : A □ B ≃g
      piBoxProd (Sum.rec (motive := fun s ↦ SimpleGraph (Sum.elim W₁' W₂' s)) F₁' F₂') :=
    (Iso.boxProdCongr isoA' isoB').trans (boxProdPiBoxProdIso F₁' F₂')
  have hFsum_fin : ∀ s : Fin r₁ ⊕ Fin r₂, Finite (Sum.elim W₁' W₂' s) := by
    rintro (p | q)
    · exact Equiv.finite_iff Equiv.ulift |>.mpr (hW₁_fin p)
    · exact Equiv.finite_iff Equiv.ulift |>.mpr (hW₂_fin q)
  have hFsum_conn : ∀ s : Fin r₁ ⊕ Fin r₂,
      (Sum.rec (motive := fun s ↦ SimpleGraph (Sum.elim W₁' W₂' s))
        F₁' F₂' s).Connected := by
    rintro (p | q)
    · exact (uliftIso (F₁ p)).connected_iff.mp (hF₁_conn p)
    · exact (uliftIso (F₂ q)).connected_iff.mp (hF₂_conn q)
  have hFsum_prime : ∀ s : Fin r₁ ⊕ Fin r₂,
      (Sum.rec (motive := fun s ↦ SimpleGraph (Sum.elim W₁' W₂' s))
        F₁' F₂' s).IsCartesianPrime := by
    rintro (p | q)
    · exact (Iso.isCartesianPrime_iff (uliftIso (F₁ p))).mp (hF₁_prime p)
    · exact (Iso.isCartesianPrime_iff (uliftIso (F₂ q))).mp (hF₂_prime q)
  let φ := isoAB.symm.trans ψ
  let π := coordEquiv hFsum_conn hFsum_prime hGconn hG φ
  let J : Set ι := {i : ι | ∃ p : Fin r₁, π (.inl p) = i}
  have hJ_nonempty : J.Nonempty := ⟨π (.inl ⟨0, hr₁⟩), ⟨0, hr₁⟩, rfl⟩
  have hJc_nonempty : Jᶜ.Nonempty := by
    refine ⟨π (.inr ⟨0, hr₂⟩), ?_⟩
    rintro ⟨p, hp⟩
    exact Sum.inl_ne_inr (π.injective hp)
  have hφ_apply : ∀ z : α × β, φ (isoAB z) = ψ z := fun z ↦ by
    change ψ (isoAB.symm (isoAB z)) = ψ z
    rw [isoAB.symm_apply_apply]
  have hisoAB_inl : ∀ (a : α) (b : β) (p : Fin r₁),
      isoAB (a, b) (.inl p) = isoA' a p := fun a b p ↦ by
    change (boxProdPiBoxProdIso F₁' F₂') ((Iso.boxProdCongr isoA' isoB') (a, b)) (.inl p) =
      isoA' a p
    rw [Iso.boxProdCongr_apply, boxProdPiBoxProdIso_apply_inl]
  have hisoAB_inr : ∀ (a : α) (b : β) (q : Fin r₂),
      isoAB (a, b) (.inr q) = isoB' b q := fun a b q ↦ by
    change (boxProdPiBoxProdIso F₁' F₂') ((Iso.boxProdCongr isoA' isoB') (a, b)) (.inr q) =
      isoB' b q
    rw [Iso.boxProdCongr_apply, boxProdPiBoxProdIso_apply_inr]
  have h_indep_B : ∀ (a : α) (b₁ b₂ : β) (i : ι), i ∈ J → ψ (a, b₁) i = ψ (a, b₂) i := by
    rintro a b₁ b₂ i ⟨p, rfl⟩
    have h1 :=
      piBoxProd_apply_coordEquiv hFsum_conn hFsum_prime hGconn hG φ (isoAB (a, b₁)) (.inl p)
    have h2 :=
      piBoxProd_apply_coordEquiv hFsum_conn hFsum_prime hGconn hG φ (isoAB (a, b₂)) (.inl p)
    rw [hφ_apply] at h1 h2
    have harg : isoAB (a, b₁) (.inl p) = isoAB (a, b₂) (.inl p) :=
      (hisoAB_inl a b₁ p).trans (hisoAB_inl a b₂ p).symm
    exact h1.trans
      ((congrArg (factorIso hFsum_conn hFsum_prime hGconn hG φ (.inl p)) harg).trans h2.symm)
  have h_indep_A : ∀ (a₁ a₂ : α) (b : β) (j : ι), j ∉ J → ψ (a₁, b) j = ψ (a₂, b) j := by
    intro a₁ a₂ b j hj
    cases hs : π.symm j with
    | inl p =>
      exact absurd ⟨p, by rw [← hs, π.apply_symm_apply]⟩ hj
    | inr q =>
      have hπq : π (.inr q) = j := by rw [← hs, π.apply_symm_apply]
      rw [← hπq]
      have h1 :=
        piBoxProd_apply_coordEquiv hFsum_conn hFsum_prime hGconn hG φ (isoAB (a₁, b)) (.inr q)
      have h2 :=
        piBoxProd_apply_coordEquiv hFsum_conn hFsum_prime hGconn hG φ (isoAB (a₂, b)) (.inr q)
      rw [hφ_apply] at h1 h2
      have harg : isoAB (a₁, b) (.inr q) = isoAB (a₂, b) (.inr q) :=
        (hisoAB_inr a₁ b q).trans (hisoAB_inr a₂ b q).symm
      exact h1.trans
        ((congrArg (factorIso hFsum_conn hFsum_prime hGconn hG φ (.inr q)) harg).trans h2.symm)
  let a₀ : α := Classical.choice hAnontriv.to_nonempty
  let b₀ : β := Classical.choice hBnontriv.to_nonempty
  let eA : A ≃g piBoxProd (fun i : J ↦ G i) :=
    { toFun := fun a i ↦ ψ (a, b₀) i.val
      invFun := fun y ↦ (ψ.symm fun i ↦ if hi : i ∈ J then y ⟨i, hi⟩ else ψ (a₀, b₀) i).1
      left_inv := fun a ↦ by
        have hz : (fun i ↦ if hi : i ∈ J then ψ (a, b₀) i else ψ (a₀, b₀) i) = ψ (a, b₀) := by
          ext i
          split_ifs with hi
          · rfl
          · exact h_indep_A a₀ a b₀ i hi
        dsimp only
        rw [hz, ψ.symm_apply_apply]
      right_inv := fun y ↦ by
        let z : ∀ i, V i := fun i ↦ if hi : i ∈ J then y ⟨i, hi⟩ else ψ (a₀, b₀) i
        let p := ψ.symm z
        have hp_snd : ψ (a₀, p.2) = ψ (a₀, b₀) := by
          ext i
          by_cases hi : i ∈ J
          · exact h_indep_B a₀ p.2 b₀ i hi
          · calc ψ (a₀, p.2) i = ψ (p.1, p.2) i := h_indep_A a₀ p.1 p.2 i hi
              _ = z i := congrFun (ψ.apply_symm_apply z) i
              _ = ψ (a₀, b₀) i := by simp [z, hi]
        have hb : p.2 = b₀ := (Prod.ext_iff.mp (ψ.injective hp_snd)).2
        ext i
        calc ψ (p.1, b₀) i.val = ψ (p.1, p.2) i.val := by rw [hb]
          _ = z i.val := congrFun (ψ.apply_symm_apply z) i.val
          _ = y i := by simp [z, i.property]
      map_rel_iff' {a₁ a₂} := by
        have hbox : A.Adj a₁ a₂ ↔ (piBoxProd G).Adj (ψ (a₁, b₀)) (ψ (a₂, b₀)) := by
          rw [ψ.map_adj_iff, boxProd_adj_left]
        rw [hbox, piBoxProd_adj, piBoxProd_adj, iff_comm]
        constructor
        · rintro ⟨i, hi, heq⟩
          have hiJ : i ∈ J := by
            by_contra hni
            exact hi.ne (h_indep_A a₁ a₂ b₀ i hni)
          exact ⟨⟨i, hiJ⟩, hi, fun k hk ↦ heq k.val fun h ↦ hk (Subtype.ext h)⟩
        · rintro ⟨⟨i, _⟩, hi, heq⟩
          refine ⟨i, hi, fun k hk ↦ ?_⟩
          by_cases hkJ : k ∈ J
          · exact heq ⟨k, hkJ⟩ fun h ↦ hk (congrArg Subtype.val h)
          · exact h_indep_A a₁ a₂ b₀ k hkJ }
  let eB : B ≃g piBoxProd (fun j : (Jᶜ : Set ι) ↦ G j) :=
    { toFun := fun b j ↦ ψ (a₀, b) j.val
      invFun := fun y ↦ (ψ.symm fun i ↦ if hi : i ∈ Jᶜ then y ⟨i, hi⟩ else ψ (a₀, b₀) i).2
      left_inv := fun b ↦ by
        have hz : (fun i ↦ if hi : i ∈ Jᶜ then ψ (a₀, b) i else ψ (a₀, b₀) i) = ψ (a₀, b) := by
          ext i
          split_ifs with hi
          · rfl
          · exact (h_indep_B a₀ b b₀ i (by simpa using hi)).symm
        dsimp only
        rw [hz, ψ.symm_apply_apply]
      right_inv := fun y ↦ by
        let z : ∀ i, V i := fun i ↦ if hi : i ∈ Jᶜ then y ⟨i, hi⟩ else ψ (a₀, b₀) i
        let p := ψ.symm z
        have hp_fst : ψ (p.1, b₀) = ψ (a₀, b₀) := by
          ext i
          by_cases hi : i ∈ J
          · calc ψ (p.1, b₀) i = ψ (p.1, p.2) i := h_indep_B p.1 b₀ p.2 i hi
              _ = z i := congrFun (ψ.apply_symm_apply z) i
              _ = ψ (a₀, b₀) i := by simp [z, hi]
          · exact h_indep_A p.1 a₀ b₀ i hi
        have ha : p.1 = a₀ := (Prod.ext_iff.mp (ψ.injective hp_fst)).1
        ext j
        calc ψ (a₀, p.2) j.val = ψ (p.1, p.2) j.val := by rw [ha]
          _ = z j.val := congrFun (ψ.apply_symm_apply z) j.val
          _ = y j := by
            dsimp [z]
            split_ifs with hj
            · rfl
            · exact absurd j.property hj
      map_rel_iff' {b₁ b₂} := by
        have hbox : B.Adj b₁ b₂ ↔ (piBoxProd G).Adj (ψ (a₀, b₁)) (ψ (a₀, b₂)) := by
          rw [ψ.map_adj_iff, boxProd_adj_right]
        rw [hbox, piBoxProd_adj, piBoxProd_adj, iff_comm]
        constructor
        · rintro ⟨j, hj, heq⟩
          have hjJc : j ∈ Jᶜ := fun hJ ↦ hj.ne (h_indep_B a₀ b₁ b₂ j hJ)
          exact ⟨⟨j, hjJc⟩, hj, fun k hk ↦ heq k.val fun h ↦ hk (Subtype.ext h)⟩
        · rintro ⟨⟨j, _⟩, hj, heq⟩
          refine ⟨j, hj, fun k hk ↦ ?_⟩
          by_cases hkJc : k ∈ Jᶜ
          · exact heq ⟨k, hkJc⟩ fun h ↦ hk (congrArg Subtype.val h)
          · exact h_indep_B a₀ b₁ b₂ k (by simpa using hkJc) }
  refine ⟨J, hJ_nonempty, hJc_nonempty, eA, eB, ?_, ?_⟩
  · intro a b i
    exact h_indep_B a b b₀ i.val i.property
  · intro a b j
    exact h_indep_A a a₀ b j.val j.property

end SubproductRefinement

/-! ### 5. Concrete Witness on `K_2 □ K_2` -/

section Witnesses

/-- Concrete witness on the 2-cube `piBoxProd (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)))`: the
coordinate-swapping automorphism induced by `Equiv.swap 0 1` maps under `boxProdCoordPermHom` to
`Equiv.swap 0 1`, which is nontrivial (`≠ 1`). -/
theorem boxProdCoordPermHom_top_fin_two_swap_ne_one :
    boxProdCoordPermHom
        (G := fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)))
        (fun _ ↦ connected_top) (fun _ ↦ isCartesianPrime_top_fin_two)
        (piBoxProdReindex (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) (Equiv.swap 0 1)) =
      Equiv.swap 0 1 ∧
    boxProdCoordPermHom
        (G := fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)))
        (fun _ ↦ connected_top) (fun _ ↦ isCartesianPrime_top_fin_two)
        (piBoxProdReindex (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) (Equiv.swap 0 1)) ≠ 1 := by
  have heq :
      boxProdCoordPermHom
          (G := fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)))
          (fun _ ↦ connected_top) (fun _ ↦ isCartesianPrime_top_fin_two)
          (piBoxProdReindex (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) (Equiv.swap 0 1)) =
        Equiv.swap 0 1 := by
    rw [boxProdCoordPermHom_apply]
    refine (eq_coordEquiv_of_exists_factorIso _ _ _ _ _
      ⟨fun _ ↦ Iso.refl, fun x i ↦ ?_⟩).symm
    simp only [piBoxProdReindex_apply, RelIso.refl_apply]
    exact congrArg x ((Equiv.swap (0 : Fin 2) 1).symm_apply_apply i)
  refine ⟨heq, ?_⟩
  rw [heq]
  intro h
  have h0 := congrArg (fun e : Equiv.Perm (Fin 2) ↦ e 0) h
  simp at h0

end Witnesses

end SimpleGraph
