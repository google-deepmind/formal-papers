module

public import PaperLib.Dynamics.Homeostasis.CoreReduction

import PaperLib.Combinatorics.Hall.Permutation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# Super-Simple Interval Decomposition and Appendage Components

This module develops the structural decomposition of single-input single-output (SISO)
homeostasis networks (`Digraph V`) into super-simple backbone intervals and appendage path
components:

1. **Strict downstream order on super-simple nodes and interval partition**:
   `Dynamics.superSimplePrecedes`, canonical enumeration `Dynamics.superSimpleOrderCount` and
   `Dynamics.superSimpleSeq`, path-order agreement across all `ιo`-simple paths
   (`Dynamics.IsIOPath.precedes_of_superSimplePrecedes`, `Dynamics.superSimpleSeq_spec`),
   interval sets `Dynamics.IsBetweenSimple` and `Dynamics.simpleInterval`
   (`Dynamics.pairwise_disjoint_simpleInterval`, `Dynamics.iUnion_simpleInterval_eq`), and
   super-simple subnetworks `Dynamics.superSimpleSubnetworkVertexSet` /
   `Dynamics.superSimpleSubnetwork`.
2. **Appendage components, no-cycle condition, and structural subnetworks**:
   `Dynamics.appendageVertexSet`, `Dynamics.appendageSubnetwork`, `Dynamics.AppendageComponent`
   (`Dynamics.AppendageComponent.pairwise_disjoint_vertexSet`,
   `Dynamics.AppendageComponent.iUnion_vertexSet_eq`), `Dynamics.complementarySubnetwork`,
   `Dynamics.SatisfiesNoCycleCondition`, `Dynamics.structuralVertexSet`, and
   `Dynamics.structuralSubnetwork`.

## Main declarations

- `Dynamics.superSimplePrecedes`, `Dynamics.superSimplePrecedes_trichotomous`,
  `Dynamics.superSimpleOrderCount`, `Dynamics.superSimpleSeq`, `Dynamics.superSimpleSeq_spec`,
  `Dynamics.IsIOPath.precedes_of_superSimplePrecedes`
- `Dynamics.IsBetweenSimple`, `Dynamics.simpleInterval`,
  `Dynamics.pairwise_disjoint_simpleInterval`, `Dynamics.iUnion_simpleInterval_eq`,
  `Dynamics.isIOPath_between_of_mem_simpleInterval`,
  `Dynamics.superSimpleSubnetworkVertexSet`, `Dynamics.superSimpleSubnetwork`
- `Dynamics.appendageVertexSet`, `Dynamics.appendageSubnetwork`, `Dynamics.AppendageComponent`,
  `Dynamics.AppendageComponent.pairwise_disjoint_vertexSet`,
  `Dynamics.AppendageComponent.iUnion_vertexSet_eq`, `Dynamics.complementarySubnetwork`,
  `Dynamics.SatisfiesNoCycleCondition`, `Dynamics.structuralVertexSet`,
  `Dynamics.structuralSubnetwork`

## References

* Xinni Lin, Fernando Antoneli, Yangyang Wang, *Automated Classification of Homeostasis
  Structure in Input-Output Networks*, arXiv:2603.08882 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset Function Matrix Relation

namespace Dynamics

/-! ### Section 1: Strict Downstream Order on Super-Simple Nodes and Interval Partition -/

section SuperSimpleOrder
variable {V : Type*}

/-- Vertex `u` strictly precedes vertex `v` in the super-simple downstream order of `(G, ι, o)`
if both `u` and `v` are super-simple nodes and `u` appears strictly before `v` along some
`ιo`-simple path. -/
@[expose] def superSimplePrecedes (G : Digraph V) (ι o u v : V) : Prop :=
  IsSuperSimpleNode G ι o u ∧ IsSuperSimpleNode G ι o v ∧
    ∃ P : List V, IsIOPath G ι o P ∧ ∃ L M R : List V, P = L ++ u :: M ++ v :: R

/-- Definitional unfolding of `Dynamics.superSimplePrecedes`. -/
lemma superSimplePrecedes_def (G : Digraph V) (ι o u v : V) :
    superSimplePrecedes G ι o u v =
      (IsSuperSimpleNode G ι o u ∧ IsSuperSimpleNode G ι o v ∧
        ∃ P : List V, IsIOPath G ι o P ∧ ∃ L M R : List V, P = L ++ u :: M ++ v :: R) := rfl

/-- Characterization of `Dynamics.superSimplePrecedes`. -/
@[simp, grind =] theorem superSimplePrecedes_iff {G : Digraph V} {ι o u v : V} :
    superSimplePrecedes G ι o u v ↔
      IsSuperSimpleNode G ι o u ∧ IsSuperSimpleNode G ι o v ∧
        ∃ P : List V, IsIOPath G ι o P ∧ ∃ L M R : List V, P = L ++ u :: M ++ v :: R := .rfl

private lemma isIOPath_mem_head {G : Digraph V} {ι o : V} {P : List V}
    (hP : IsIOPath G ι o P) : ι ∈ P :=
  List.mem_of_head? hP.1.2.1

private lemma isIOPath_mem_getLast {G : Digraph V} {ι o : V} {P : List V}
    (hP : IsIOPath G ι o P) : o ∈ P :=
  List.mem_of_getLast? hP.1.2.2

private lemma isIOPath_ne {G : Digraph V} {ι o : V} {P : List V} (hP : IsIOPath G ι o P) :
    ι ≠ o := by
  intro heq
  obtain ⟨x, t, rfl⟩ : ∃ x t, P = x :: t := by
    cases P with
    | nil => exact absurd rfl hP.1.1.ne_nil
    | cons x t => exact ⟨x, t, rfl⟩
  have hx : x = ι := by simpa using hP.1.2.1
  cases t with
  | nil => simp at hP
  | cons y ys =>
    have hlast : (y :: ys).getLast (List.cons_ne_nil _ _) = o := by
      simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast] using hP.1.2.2
    have hmem : o ∈ y :: ys := hlast ▸ List.getLast_mem (List.cons_ne_nil _ _)
    subst heq
    subst hx
    exact (List.nodup_cons.mp hP.1.1.nodup).1 hmem

private lemma reflTransGen_induce_of_isChain {D : Digraph V} {S : Set V} {P : List V}
    (hchain : P.IsChain D.Adj) (hmem : ∀ v ∈ P, v ∈ S) {u v : V}
    (hu : P.head? = some u) (hv : P.getLast? = some v) :
    ReflTransGen (D.induce S).Adj ⟨u, hmem u (List.mem_of_head? hu)⟩
      ⟨v, hmem v (List.mem_of_getLast? hv)⟩ := by
  induction P generalizing u with
  | nil => simp at hu
  | cons x xs ih =>
    have hxu : x = u := by simpa using hu
    subst hxu
    cases xs with
    | nil =>
      have hxv : x = v := by simpa using hv
      subst hxv
      exact .refl
    | cons y ys =>
      have hxy : D.Adj x y := (List.isChain_cons_cons.mp hchain).1
      have hrest : (y :: ys).IsChain D.Adj := (List.isChain_cons_cons.mp hchain).2
      have hmem' : ∀ w ∈ y :: ys, w ∈ S := fun w hw ↦ hmem w (List.mem_cons_of_mem x hw)
      have hv' : (y :: ys).getLast? = some v := by simpa [List.getLast?_cons_cons] using hv
      exact ReflTransGen.head (Digraph.induce_adj.mpr hxy) (ih hrest hmem' rfl hv')

private lemma exists_isIOPath_avoiding_of_reflTransGen {G : Digraph V} {ι o : V} {B : Set V}
    (hne : ι ≠ o) (hι : ι ∉ B) (ho : o ∉ B)
    (hreach : ReflTransGen (G.induce {v | v ∉ B}).Adj ⟨ι, hι⟩ ⟨o, ho⟩) :
    ∃ P : List V, IsIOPath G ι o P ∧ ∀ v ∈ P, v ∉ B := by
  have hne' : (⟨ι, hι⟩ : {v : V // v ∉ B}) ≠ ⟨o, ho⟩ := fun h ↦ hne (congrArg Subtype.val h)
  obtain ⟨P', hP'⟩ := exists_isIOPath_of_isDownstream hne' hreach
  refine ⟨P'.map Subtype.val, ⟨hP'.1.map_subtypeVal, by simpa using hP'.2⟩, fun v hv ↦ ?_⟩
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
  exact x.property

private lemma split_two_of_nodup {α : Type*} {P : List α} (hnd : P.Nodup) {u v : α}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) :
    (∃ L M R : List α, P = L ++ u :: M ++ v :: R) ∨
      (∃ L M R : List α, P = L ++ v :: M ++ u :: R) := by
  obtain ⟨L, R, rfl⟩ := List.mem_iff_append.mp hu
  rcases List.mem_append.mp hv with hvL | hvR
  · obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.mp hvL
    exact .inr ⟨L₁, L₂, R, by simp [List.append_assoc]⟩
  · rcases List.mem_cons.mp hvR with rfl | hvR'
    · exact (hne rfl).elim
    · obtain ⟨M, R₂, rfl⟩ := List.mem_iff_append.mp hvR'
      exact .inl ⟨L, M, R₂, by simp [List.append_assoc]⟩

private lemma idxOf_lt_idxOf_of_append {α : Type*} [DecidableEq α] {P L M R : List α}
    (hnd : P.Nodup) {u v : α} (hEq : P = L ++ u :: M ++ v :: R) :
    P.idxOf u < P.idxOf v := by
  subst hEq
  have hi : (L ++ u :: M ++ v :: R).idxOf u = L.length := by
    have hget : (L ++ u :: M ++ v :: R)[L.length]'(by simp) = u := by simp
    have h := hnd.idxOf_getElem L.length (by simp)
    rwa [hget] at h
  have hj : (L ++ u :: M ++ v :: R).idxOf v = (L ++ u :: M).length := by
    have hget : (L ++ u :: M ++ v :: R)[(L ++ u :: M).length]'(by simp) = v := by simp
    have h := hnd.idxOf_getElem (L ++ u :: M).length (by simp)
    rwa [hget] at h
  rw [hi, hj]
  simp only [List.length_append, List.length_cons]
  omega

private lemma not_both_precedes {α : Type*} {P : List α} (hnd : P.Nodup) {u v : α} :
    ¬ ((∃ L M R : List α, P = L ++ u :: M ++ v :: R) ∧
        (∃ L M R : List α, P = L ++ v :: M ++ u :: R)) := by
  classical
  rintro ⟨⟨L₁, M₁, R₁, h1⟩, ⟨L₂, M₂, R₂, h2⟩⟩
  have hlt1 := idxOf_lt_idxOf_of_append hnd h1
  have hlt2 := idxOf_lt_idxOf_of_append hnd h2
  omega

private lemma isIOPath_prefix_of_precedes {G : Digraph V} {ι o : V} {P L M R : List V}
    (hP : IsIOPath G ι o P) {u v : V} (hEq : P = L ++ u :: M ++ v :: R) :
    (L ++ [u]).IsChain G.Adj ∧ (L ++ [u]).head? = some ι ∧
      (L ++ [u]).getLast? = some u ∧ v ∉ L ++ [u] ∧ v ≠ ι := by
  have hEq' : P = (L ++ [u]) ++ (M ++ v :: R) := by rw [hEq]; simp [List.append_assoc]
  have hnd := hP.1.1.nodup
  have hchain := hP.1.1.isChain
  rw [hEq'] at hnd hchain
  have hch := (List.isChain_append.mp hchain).1
  have hhead : (L ++ [u]).head? = some ι := by
    rw [← hP.1.2.1, hEq']
    exact (List.head?_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ (by simp))).symm
  have hlast : (L ++ [u]).getLast? = some u := by simp
  have hv_not : v ∉ L ++ [u] := fun hv ↦
    (List.nodup_append.mp hnd).2.2 v hv v (by simp) rfl
  have hvι : v ≠ ι := fun h ↦ hv_not (h ▸ List.mem_of_head? hhead)
  exact ⟨hch, hhead, hlast, hv_not, hvι⟩

private lemma isIOPath_suffix_of_precedes {G : Digraph V} {ι o : V} {P L M R : List V}
    (hP : IsIOPath G ι o P) {u v : V} (hEq : P = L ++ u :: M ++ v :: R) :
    (v :: R).IsChain G.Adj ∧ (v :: R).head? = some v ∧
      (v :: R).getLast? = some o ∧ u ∉ v :: R ∧ u ≠ o := by
  have hEq' : P = (L ++ u :: M) ++ (v :: R) := hEq
  have hnd := hP.1.1.nodup
  have hchain := hP.1.1.isChain
  rw [hEq'] at hnd hchain
  have hch := (List.isChain_append.mp hchain).2.1
  have hhead : (v :: R).head? = some v := rfl
  have hlast : (v :: R).getLast? = some o := by
    rw [← hP.1.2.2, hEq']
    exact (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)).symm
  have hu_not : u ∉ v :: R := fun hu ↦
    (List.nodup_append.mp hnd).2.2 u (by simp) u hu rfl
  have huo : u ≠ o := fun h ↦ hu_not (h ▸ List.mem_of_getLast? hlast)
  exact ⟨hch, hhead, hlast, hu_not, huo⟩

private lemma not_superSimple_of_avoiding_split {G : Digraph V} {ι o v ρ : V}
    (hιo : ι ≠ o) {A B : List V}
    (hchA : A.IsChain G.Adj) (hhdA : A.head? = some ι) (hltA : A.getLast? = some v)
    (hρA : ρ ∉ A)
    (hchB : B.IsChain G.Adj) (hhdB : B.head? = some v) (hltB : B.getLast? = some o)
    (hρB : ρ ∉ B) :
    ¬ IsSuperSimpleNode G ι o ρ := by
  intro hρ_ss
  have hρι : ι ∉ ({ρ} : Set V) :=
    fun h ↦ hρA ((Set.mem_singleton_iff.mp h) ▸ List.mem_of_head? hhdA)
  have hρo : o ∉ ({ρ} : Set V) :=
    fun h ↦ hρB ((Set.mem_singleton_iff.mp h) ▸ List.mem_of_getLast? hltB)
  have hvρ : v ∉ ({ρ} : Set V) :=
    fun h ↦ hρA ((Set.mem_singleton_iff.mp h) ▸ List.mem_of_getLast? hltA)
  have hmemA : ∀ x ∈ A, x ∉ ({ρ} : Set V) := fun x hx hxr ↦
    hρA ((Set.mem_singleton_iff.mp hxr) ▸ hx)
  have hmemB : ∀ x ∈ B, x ∉ ({ρ} : Set V) := fun x hx hxr ↦
    hρB ((Set.mem_singleton_iff.mp hxr) ▸ hx)
  have h1 : ReflTransGen (G.induce {x : V | x ∉ ({ρ} : Set V)}).Adj ⟨ι, hρι⟩ ⟨v, hvρ⟩ :=
    reflTransGen_induce_of_isChain hchA hmemA hhdA hltA
  have h2 : ReflTransGen (G.induce {x : V | x ∉ ({ρ} : Set V)}).Adj ⟨v, hvρ⟩ ⟨o, hρo⟩ :=
    reflTransGen_induce_of_isChain hchB hmemB hhdB hltB
  obtain ⟨P, hP, hPavoid⟩ :=
    exists_isIOPath_avoiding_of_reflTransGen hιo hρι hρo (h1.trans h2)
  exact hPavoid ρ ((isSuperSimpleNode_iff.mp hρ_ss).2 P hP) (Set.mem_singleton ρ)

/-- If `u` strictly precedes `v` in the super-simple downstream order, then `u` precedes `v`
along **every** `ιo`-simple path `P` of `G`. -/
theorem IsIOPath.precedes_of_superSimplePrecedes {G : Digraph V} {ι o u v : V}
    (huv : superSimplePrecedes G ι o u v) {P : List V} (hP : IsIOPath G ι o P) :
    ∃ L M R : List V, P = L ++ u :: M ++ v :: R := by
  obtain ⟨hu_ss, hv_ss, P₁, hP₁, L₁, M₁, R₁, hEq₁⟩ := huv
  have h1 := isIOPath_prefix_of_precedes hP₁ hEq₁
  have hunev : u ≠ v := fun h ↦ h1.2.2.2.1 (by simp [h])
  rcases split_two_of_nodup hP.1.1.nodup
      ((isSuperSimpleNode_iff.mp hu_ss).2 P hP) ((isSuperSimpleNode_iff.mp hv_ss).2 P hP)
      hunev with h | ⟨L₂, M₂, R₂, hEq₂⟩
  · exact h
  · have h2 := isIOPath_suffix_of_precedes hP hEq₂
    exact (not_superSimple_of_avoiding_split (isIOPath_ne hP) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 hv_ss).elim

/-- Characterization of `superSimplePrecedes` via `List.idxOf` when `[DecidableEq V]`. -/
theorem superSimplePrecedes_iff_idxOf [DecidableEq V] {G : Digraph V} {ι o u v : V} :
    superSimplePrecedes G ι o u v ↔
      IsSuperSimpleNode G ι o u ∧ IsSuperSimpleNode G ι o v ∧
        ∃ P : List V, IsIOPath G ι o P ∧ P.idxOf u < P.idxOf v := by
  refine ⟨fun ⟨hu, hv, P, hP, L, M, R, hEq⟩ ↦
      ⟨hu, hv, P, hP, idxOf_lt_idxOf_of_append hP.1.1.nodup hEq⟩,
    fun ⟨hu, hv, P, hP, hlt⟩ ↦ ?_⟩
  have hne : u ≠ v := fun h ↦ by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
  rcases split_two_of_nodup hP.1.1.nodup
      ((isSuperSimpleNode_iff.mp hu).2 P hP) ((isSuperSimpleNode_iff.mp hv).2 P hP) hne with
    h | ⟨L, M, R, hEq⟩
  · exact ⟨hu, hv, P, hP, h⟩
  · exfalso
    have hlt' := idxOf_lt_idxOf_of_append hP.1.1.nodup hEq
    omega

/-- `superSimplePrecedes` is irreflexive. -/
theorem superSimplePrecedes_irrefl {G : Digraph V} {ι o u : V} :
    ¬ superSimplePrecedes G ι o u u := by
  rintro ⟨_, _, P, hP, L, M, R, hEq⟩
  exact (isIOPath_prefix_of_precedes hP hEq).2.2.2.1 (by simp)

/-- `superSimplePrecedes` is asymmetric. -/
theorem superSimplePrecedes_asymm {G : Digraph V} {ι o u v : V}
    (huv : superSimplePrecedes G ι o u v) : ¬ superSimplePrecedes G ι o v u := by
  intro hvu
  obtain ⟨_, _, P, hP, h1⟩ := huv
  exact not_both_precedes hP.1.1.nodup ⟨h1, hP.precedes_of_superSimplePrecedes hvu⟩

/-- `superSimplePrecedes` is transitive. -/
theorem superSimplePrecedes_trans {G : Digraph V} {ι o u v w : V}
    (huv : superSimplePrecedes G ι o u v) (hvw : superSimplePrecedes G ι o v w) :
    superSimplePrecedes G ι o u w := by
  classical
  obtain ⟨hu, _, P, hP, L₁, M₁, R₁, h1⟩ := huv
  obtain ⟨_, hw, _⟩ := superSimplePrecedes_iff.mp hvw
  obtain ⟨L₂, M₂, R₂, h2⟩ := hP.precedes_of_superSimplePrecedes hvw
  have hlt1 := idxOf_lt_idxOf_of_append hP.1.1.nodup h1
  have hlt2 := idxOf_lt_idxOf_of_append hP.1.1.nodup h2
  exact superSimplePrecedes_iff_idxOf.mpr ⟨hu, hw, P, hP, hlt1.trans hlt2⟩

/-- Any two super-simple nodes are comparable under `superSimplePrecedes`. -/
theorem superSimplePrecedes_trichotomous {G : Digraph V} {ι o u v : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    (hu : IsSuperSimpleNode G ι o u) (hv : IsSuperSimpleNode G ι o v) :
    u = v ∨ superSimplePrecedes G ι o u v ∨ superSimplePrecedes G ι o v u := by
  by_cases huv : u = v
  · exact .inl huv
  · obtain ⟨P, hP⟩ := exists_isIOPath_of_isDownstream hne hdown
    rcases split_two_of_nodup hP.1.1.nodup
        ((isSuperSimpleNode_iff.mp hu).2 P hP) ((isSuperSimpleNode_iff.mp hv).2 P hP) huv with
      h | h
    · exact .inr (.inl ⟨hu, hv, P, hP, h⟩)
    · exact .inr (.inr ⟨hv, hu, P, hP, h⟩)

/-- The number `q` of super-simple intervals (`q + 1` super-simple nodes `ι = ρ₀ < ⋯ < ρ_q = o`).
-/
@[expose] noncomputable def superSimpleOrderCount (G : Digraph V) (ι o : V) : ℕ :=
  Nat.card {v : V // IsSuperSimpleNode G ι o v} - 1

/-- Definitional unfolding of `Dynamics.superSimpleOrderCount`. -/
lemma superSimpleOrderCount_def (G : Digraph V) (ι o : V) :
    superSimpleOrderCount G ι o = Nat.card {v : V // IsSuperSimpleNode G ι o v} - 1 := rfl

private lemma two_le_card_superSimple [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    2 ≤ Nat.card {v : V // IsSuperSimpleNode G ι o v} := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsub : ({ι, o} : Finset V) ⊆ Finset.univ.filter (IsSuperSimpleNode G ι o) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with rfl | rfl
    · exact isSuperSimpleNode_input hne hdown
    · exact isSuperSimpleNode_output hne hdown
  have hcard : ({ι, o} : Finset V).card = 2 := Finset.card_pair hne
  exact hcard ▸ Finset.card_le_card hsub

/-- When `ι ≠ o` and `IsDownstream G ι o`, there is at least one super-simple interval (`q ≥ 1`).
-/
theorem one_le_superSimpleOrderCount [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    1 ≤ superSimpleOrderCount G ι o := by
  have h2 := two_le_card_superSimple hne hdown
  rw [superSimpleOrderCount_def]
  omega

private lemma idxOf_filter_lt {α : Type*} [DecidableEq α] (P : List α) (p : α → Bool)
    (hnd : P.Nodup) {x y : α} (hx : p x = true) (hy : p y = true)
    (hlt : (P.filter p).idxOf x < (P.filter p).idxOf y) :
    P.idxOf x < P.idxOf y := by
  induction P with
  | nil => simp at hlt
  | cons z zs ih =>
    rw [List.filter_cons] at hlt
    rcases eq_or_ne z x with rfl | hzx
    · simp only [hx, ↓reduceIte, List.idxOf_cons_self] at hlt
      have hne : z ≠ y := fun h ↦ by subst h; simp at hlt
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
      omega
    · rcases eq_or_ne z y with rfl | hzy
      · simp only [hy, ↓reduceIte, List.idxOf_cons_self] at hlt
        omega
      · rw [List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy]
        cases hzp : p z
        · simp only [hzp, Bool.false_eq_true, ↓reduceIte] at hlt
          exact Nat.succ_lt_succ (ih (List.nodup_cons.mp hnd).2 hlt)
        · simp only [hzp, ↓reduceIte, List.idxOf_cons_ne _ hzx, List.idxOf_cons_ne _ hzy] at hlt
          exact Nat.succ_lt_succ (ih (List.nodup_cons.mp hnd).2 (Nat.succ_lt_succ_iff.mp hlt))

private lemma exists_superSimpleList [Finite V] (G : Digraph V) (ι o : V)
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ IsSuperSimpleNode G ι o v) ∧
      L.length = superSimpleOrderCount G ι o + 1 ∧
      ∃ P₀ : List V, IsIOPath G ι o P₀ ∧
        ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b →
          ∀ [DecidableEq V], P₀.idxOf (L[a]'ha) < P₀.idxOf (L[b]'hb) := by
  classical
  cases nonempty_fintype V
  obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream hne hdown
  let p : V → Bool := fun v ↦ decide (IsSuperSimpleNode G ι o v)
  let L := P₀.filter p
  have hnd : L.Nodup := hP₀.1.1.nodup.filter _
  have hmem : ∀ v, v ∈ L ↔ IsSuperSimpleNode G ι o v := fun v ↦ by
    simp only [L, p, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hv ↦ hv.2, fun hv ↦ ⟨(isSuperSimpleNode_iff.mp hv).2 P₀ hP₀, hv⟩⟩
  have hcard : L.length = Nat.card {v : V // IsSuperSimpleNode G ι o v} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simp [hmem v]
  have h2 := two_le_card_superSimple hne hdown
  have hlen : L.length = superSimpleOrderCount G ι o + 1 := by
    rw [superSimpleOrderCount_def]
    omega
  refine ⟨L, hnd, hmem, hlen, P₀, hP₀, fun a b ha hb hab _ ↦ ?_⟩
  have hx : p (L[a]'ha) = true := decide_eq_true ((hmem _).mp (List.getElem_mem ha))
  have hy : p (L[b]'hb) = true := decide_eq_true ((hmem _).mp (List.getElem_mem hb))
  have hltL : L.idxOf (L[a]'ha) < L.idxOf (L[b]'hb) := by
    rw [hnd.idxOf_getElem a ha, hnd.idxOf_getElem b hb]
    exact hab
  convert idxOf_filter_lt P₀ p hP₀.1.1.nodup hx hy hltL

/-- Canonical strictly downstream-ordered enumeration `ι = ρ₀, ρ₁, ..., ρ_q = o` of all
super-simple nodes of `(G, ι, o)`. -/
noncomputable def superSimpleSeq (G : Digraph V) (ι o : V) :
    Fin (superSimpleOrderCount G ι o + 1) → V := by
  classical
  exact if h : Finite V ∧ ι ≠ o ∧ IsDownstream G ι o then
    let _ : Finite V := h.1
    fun i ↦ (Classical.choose (exists_superSimpleList G ι o h.2.1 h.2.2))[i.val]'(by
      have hlen := (Classical.choose_spec (exists_superSimpleList G ι o h.2.1 h.2.2)).2.2.1
      exact Nat.lt_of_lt_of_eq i.isLt hlen.symm)
  else fun _ ↦ ι

private lemma superSimpleSeq_eq_getElem [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) (i : Fin (superSimpleOrderCount G ι o + 1)) :
    superSimpleSeq G ι o i =
      (Classical.choose (exists_superSimpleList G ι o hne hdown))[i.val]'(by
        have hlen := (Classical.choose_spec (exists_superSimpleList G ι o hne hdown)).2.2.1
        exact Nat.lt_of_lt_of_eq i.isLt hlen.symm) := by
  classical
  rw [superSimpleSeq]
  split_ifs with h
  · rfl
  · exact absurd ⟨‹Finite V›, hne, hdown⟩ h

/-- `superSimpleSeq` is injective whenever `ι ≠ o` and `IsDownstream G ι o`. -/
theorem superSimpleSeq_injective [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    Function.Injective (superSimpleSeq G ι o) := by
  intro i j hij
  simp only [superSimpleSeq_eq_getElem hne hdown] at hij
  have hnd := (Classical.choose_spec (exists_superSimpleList G ι o hne hdown)).1
  have hlen := (Classical.choose_spec (exists_superSimpleList G ι o hne hdown)).2.2.1
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  exact Fin.ext (Fin.mk.inj (@hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij))

/-- The range of `superSimpleSeq` is precisely the set of super-simple nodes of `(G, ι, o)`. -/
theorem mem_range_superSimpleSeq_iff [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) {v : V} :
    v ∈ Set.range (superSimpleSeq G ι o) ↔ IsSuperSimpleNode G ι o v := by
  have hspec := Classical.choose_spec (exists_superSimpleList G ι o hne hdown)
  rw [← hspec.2.1 v, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩
    rw [superSimpleSeq_eq_getElem hne hdown]
    exact ⟨i.val, _, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, hspec.2.2.1 ▸ hk⟩, ?_⟩
    simp only [superSimpleSeq_eq_getElem hne hdown]

/-- Order-preservation of `superSimpleSeq`: `superSimpleSeq G ι o i` strictly precedes
`superSimpleSeq G ι o j` if and only if `i < j`. -/
theorem superSimplePrecedes_superSimpleSeq_iff [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    {i j : Fin (superSimpleOrderCount G ι o + 1)} :
    superSimplePrecedes G ι o (superSimpleSeq G ι o i) (superSimpleSeq G ι o j) ↔ i < j := by
  classical
  let L := Classical.choose (exists_superSimpleList G ι o hne hdown)
  obtain ⟨hnd, _, hlen, P₀, hP₀, hidx_sub⟩ :=
    Classical.choose_spec (exists_superSimpleList G ι o hne hdown)
  have hi_ss : IsSuperSimpleNode G ι o (superSimpleSeq G ι o i) :=
    (mem_range_superSimpleSeq_iff hne hdown).mp ⟨i, rfl⟩
  have hj_ss : IsSuperSimpleNode G ι o (superSimpleSeq G ι o j) :=
    (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j, rfl⟩
  constructor
  · intro hij
    by_contra hle
    rcases eq_or_lt_of_not_gt hle with rfl | hji
    · exact superSimplePrecedes_irrefl hij
    · obtain ⟨A, B, C, h1eq⟩ := hP₀.precedes_of_superSimplePrecedes hij
      have hlt1 := idxOf_lt_idxOf_of_append hP₀.1.1.nodup h1eq
      simp only [superSimpleSeq_eq_getElem hne hdown] at hlt1
      have hlt2 := hidx_sub j.val i.val (by omega) (by omega) hji
      omega
  · intro hij
    rw [superSimplePrecedes_iff_idxOf]
    refine ⟨hi_ss, hj_ss, P₀, hP₀, ?_⟩
    simp only [superSimpleSeq_eq_getElem hne hdown]
    exact hidx_sub i.val j.val (by omega) (by omega) hij

/-- Every `ιo`-simple path `P` visits `superSimpleSeq G ι o i` strictly before
`superSimpleSeq G ι o j` whenever `i < j`. -/
theorem isIOPath_superSimpleSeq_precedes [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) {P : List V} (hP : IsIOPath G ι o P)
    {i j : Fin (superSimpleOrderCount G ι o + 1)} (hij : i < j) :
    ∃ L M R : List V, P = L ++ superSimpleSeq G ι o i :: M ++ superSimpleSeq G ι o j :: R :=
  hP.precedes_of_superSimplePrecedes ((superSimplePrecedes_superSimpleSeq_iff hne hdown).mpr hij)

/-- The first super-simple node `superSimpleSeq G ι o 0` equals `ι`. -/
theorem superSimpleSeq_zero [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    superSimpleSeq G ι o 0 = ι := by
  obtain ⟨k, hk⟩ := (mem_range_superSimpleSeq_iff hne hdown).mpr (isSuperSimpleNode_input hne hdown)
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · exact (Fin.ext hk0 : k = 0) ▸ hk
  · exfalso
    obtain ⟨P, hP⟩ := exists_isIOPath_of_isDownstream hne hdown
    have h0lt : (0 : Fin (superSimpleOrderCount G ι o + 1)) < k := hkpos
    obtain ⟨L, M, R, hEq⟩ := isIOPath_superSimpleSeq_precedes hne hdown hP h0lt
    rw [hk] at hEq
    exact (isIOPath_prefix_of_precedes hP hEq).2.2.2.2 rfl

/-- The last super-simple node `superSimpleSeq G ι o ⟨superSimpleOrderCount G ι o, _⟩` equals
`o`. -/
theorem superSimpleSeq_last [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    superSimpleSeq G ι o ⟨superSimpleOrderCount G ι o, Nat.lt_succ_self _⟩ = o := by
  obtain ⟨k, hk⟩ :=
    (mem_range_superSimpleSeq_iff hne hdown).mpr (isSuperSimpleNode_output hne hdown)
  rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hklt
  · exact hk
  · exfalso
    obtain ⟨P, hP⟩ := exists_isIOPath_of_isDownstream hne hdown
    obtain ⟨L, M, R, hEq⟩ := isIOPath_superSimpleSeq_precedes hne hdown hP hklt
    rw [hk] at hEq
    exact (isIOPath_suffix_of_precedes hP hEq).2.2.2.2 rfl

/-- Bundled specification of `superSimpleOrderCount` and `superSimpleSeq`. -/
theorem superSimpleSeq_spec [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    1 ≤ superSimpleOrderCount G ι o ∧
      superSimpleSeq G ι o 0 = ι ∧
      superSimpleSeq G ι o ⟨superSimpleOrderCount G ι o, Nat.lt_succ_self _⟩ = o ∧
      Function.Injective (superSimpleSeq G ι o) ∧
      (∀ v, v ∈ Set.range (superSimpleSeq G ι o) ↔ IsSuperSimpleNode G ι o v) ∧
      (∀ P, IsIOPath G ι o P →
        ∀ i j : Fin (superSimpleOrderCount G ι o + 1), i < j →
          ∃ L M R, P = L ++ superSimpleSeq G ι o i :: M ++ superSimpleSeq G ι o j :: R) :=
  ⟨one_le_superSimpleOrderCount hne hdown, superSimpleSeq_zero hne hdown,
    superSimpleSeq_last hne hdown, superSimpleSeq_injective hne hdown,
    fun _ ↦ mem_range_superSimpleSeq_iff hne hdown,
    fun _ hP _ _ hij ↦ isIOPath_superSimpleSeq_precedes hne hdown hP hij⟩

/-- A non-super-simple simple node `v` lies strictly between super-simple nodes `ρ₁` and `ρ₂`
if `v` appears strictly between `ρ₁` and `ρ₂` along at least one `ιo`-simple path of `G`. -/
@[expose] def IsBetweenSimple (G : Digraph V) (ι o ρ₁ ρ₂ v : V) : Prop :=
  IsSimpleNode G ι o v ∧ ¬ IsSuperSimpleNode G ι o v ∧
    ∃ P : List V, IsIOPath G ι o P ∧
      ∃ L M₁ M₂ R : List V, P = L ++ ρ₁ :: (M₁ ++ v :: (M₂ ++ ρ₂ :: R))

/-- Definitional unfolding of `Dynamics.IsBetweenSimple`. -/
lemma isBetweenSimple_def (G : Digraph V) (ι o ρ₁ ρ₂ v : V) :
    IsBetweenSimple G ι o ρ₁ ρ₂ v =
      (IsSimpleNode G ι o v ∧ ¬ IsSuperSimpleNode G ι o v ∧
        ∃ P : List V, IsIOPath G ι o P ∧
          ∃ L M₁ M₂ R : List V, P = L ++ ρ₁ :: (M₁ ++ v :: (M₂ ++ ρ₂ :: R))) := rfl

/-- Characterization of `Dynamics.IsBetweenSimple`. -/
@[simp, grind =] theorem isBetweenSimple_iff {G : Digraph V} {ι o ρ₁ ρ₂ v : V} :
    IsBetweenSimple G ι o ρ₁ ρ₂ v ↔
      IsSimpleNode G ι o v ∧ ¬ IsSuperSimpleNode G ι o v ∧
        ∃ P : List V, IsIOPath G ι o P ∧
          ∃ L M₁ M₂ R : List V, P = L ++ ρ₁ :: (M₁ ++ v :: (M₂ ++ ρ₂ :: R)) := .rfl

/-- The `j`-th open simple interval `L_j` (`0 ≤ j < q`) of non-super-simple simple nodes lying
strictly between `superSimpleSeq G ι o j.castSucc` and `superSimpleSeq G ι o j.succ`. -/
@[expose] def simpleInterval (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) : Set V :=
  {v : V | IsBetweenSimple G ι o
    (superSimpleSeq G ι o j.castSucc) (superSimpleSeq G ι o j.succ) v}

/-- Definitional unfolding of `Dynamics.simpleInterval`. -/
lemma simpleInterval_def (G : Digraph V) (ι o : V)
    (j : Fin (superSimpleOrderCount G ι o)) :
    simpleInterval G ι o j =
      {v : V | IsBetweenSimple G ι o
        (superSimpleSeq G ι o j.castSucc) (superSimpleSeq G ι o j.succ) v} := rfl

/-- Membership characterization for `Dynamics.simpleInterval`. -/
@[simp, grind =] theorem mem_simpleInterval_iff {G : Digraph V} {ι o : V}
    {j : Fin (superSimpleOrderCount G ι o)} {v : V} :
    v ∈ simpleInterval G ι o j ↔
      IsBetweenSimple G ι o
        (superSimpleSeq G ι o j.castSucc) (superSimpleSeq G ι o j.succ) v := .rfl

/-- Every vertex in `simpleInterval G ι o j` is a simple node. -/
theorem isSimpleNode_of_mem_simpleInterval {G : Digraph V} {ι o : V}
    {j : Fin (superSimpleOrderCount G ι o)} {v : V} (hv : v ∈ simpleInterval G ι o j) :
    IsSimpleNode G ι o v := hv.1

/-- No vertex in `simpleInterval G ι o j` is super-simple. -/
theorem not_isSuperSimpleNode_of_mem_simpleInterval {G : Digraph V} {ι o : V}
    {j : Fin (superSimpleOrderCount G ι o)} {v : V} (hv : v ∈ simpleInterval G ι o j) :
    ¬ IsSuperSimpleNode G ι o v := hv.2.1

/-- Along any `ιo`-simple path `P`, every vertex appearing strictly between
`superSimpleSeq G ι o j.castSucc` and `superSimpleSeq G ι o j.succ` belongs to
`simpleInterval G ι o j`. -/
theorem mem_simpleInterval_of_isIOPath_between [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    (j : Fin (superSimpleOrderCount G ι o)) {P L M R : List V} (hP : IsIOPath G ι o P)
    (hEq : P = L ++ superSimpleSeq G ι o j.castSucc :: (M ++ superSimpleSeq G ι o j.succ :: R))
    {v : V} (hvM : v ∈ M) :
    v ∈ simpleInterval G ι o j := by
  classical
  obtain ⟨M₁, M₂, rfl⟩ := List.mem_iff_append.mp hvM
  have hvP : v ∈ P := by rw [hEq]; simp
  have hv_simp : IsSimpleNode G ι o v := isSimpleNode_iff.mpr ⟨P, hP, hvP⟩
  have hv_not_ss : ¬ IsSuperSimpleNode G ι o v := by
    intro hv_ss
    obtain ⟨k, rfl⟩ := (mem_range_superSimpleSeq_iff hne hdown).mpr hv_ss
    have hlt1 : j.castSucc < k := by
      rw [← superSimplePrecedes_superSimpleSeq_iff hne hdown]
      exact ⟨(mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.castSucc, rfl⟩, hv_ss, P, hP,
        L, M₁, M₂ ++ superSimpleSeq G ι o j.succ :: R, by simpa [List.append_assoc] using hEq⟩
    have hlt2 : k < j.succ := by
      rw [← superSimplePrecedes_superSimpleSeq_iff hne hdown]
      exact ⟨hv_ss, (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩, P, hP,
        L ++ superSimpleSeq G ι o j.castSucc :: M₁, M₂, R, by simpa [List.append_assoc] using hEq⟩
    exact absurd (Nat.lt_of_lt_of_le hlt1 (Nat.lt_succ_iff.mp hlt2)) (Nat.lt_irrefl _)
  exact ⟨hv_simp, hv_not_ss, P, hP, L, M₁, M₂, R, by simpa [List.append_assoc] using hEq⟩

private lemma between_exists_path_prefix_suffix {G : Digraph V} {ι o ρ₁ ρ₂ v : V}
    (hb : IsBetweenSimple G ι o ρ₁ ρ₂ v) :
    ∃ P : List V, IsIOPath G ι o P ∧
      ∃ L R : List V, P = L ++ v :: R ∧
        (L ++ [v]).IsChain G.Adj ∧ (L ++ [v]).head? = some ι ∧ (L ++ [v]).getLast? = some v ∧
        (v :: R).IsChain G.Adj ∧ (v :: R).head? = some v ∧ (v :: R).getLast? = some o ∧
        ρ₁ ∈ L ∧ ρ₂ ∈ R := by
  obtain ⟨_, _, P, hP, L, M₁, M₂, R, hEq⟩ := hb
  refine ⟨P, hP, L ++ ρ₁ :: M₁, M₂ ++ ρ₂ :: R, by simpa [List.append_assoc] using hEq, ?_⟩
  have h1 := isIOPath_prefix_of_precedes hP (L := L ++ ρ₁ :: M₁) (u := v) (M := M₂) (v := ρ₂)
    (R := R) (by simpa [List.append_assoc] using hEq)
  have h2 := isIOPath_suffix_of_precedes hP (L := L) (u := ρ₁) (M := M₁) (v := v)
    (R := M₂ ++ ρ₂ :: R) (by simpa [List.append_assoc] using hEq)
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2.1, h2.2.2.1, by simp, by simp⟩

/-- The simple intervals `simpleInterval G ι o j` (`j : Fin q`) are pairwise disjoint. -/
theorem pairwise_disjoint_simpleInterval [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    Pairwise (fun j k : Fin (superSimpleOrderCount G ι o) ↦
      Disjoint (simpleInterval G ι o j) (simpleInterval G ι o k)) := by
  classical
  suffices hlt : ∀ ⦃j k : Fin (superSimpleOrderCount G ι o)⦄, j < k →
      Disjoint (simpleInterval G ι o j) (simpleInterval G ι o k) by
    intro j k hne_jk
    rcases lt_or_gt_of_ne hne_jk with h | h
    · exact hlt h
    · exact (hlt h).symm
  intro j k hjk
  rw [Set.disjoint_left]
  intro v hvj hvk
  obtain ⟨P₁, hP₁, L₁, R₁, hEq₁, hch₁, hhd₁, hlt₁, _, _, _, _, hρ₂R₁⟩ :=
    between_exists_path_prefix_suffix hvj
  obtain ⟨P₂, hP₂, L₂, R₂, hEq₂, hchA₂, hhdA₂, hltA₂, hch₂, hhd₂, hlt₂, hρ₁L₂, _⟩ :=
    between_exists_path_prefix_suffix hvk
  let ρ := superSimpleSeq G ι o j.succ
  have hρ_not_L₁ : ρ ∉ L₁ ++ [v] := by
    have hdisj := (List.nodup_append.mp (hEq₁ ▸ hP₁.1.1.nodup)).2.2
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hdisj ρ h ρ (List.mem_cons_of_mem v hρ₂R₁) rfl
    · have hrv : ρ = v := by simpa using h
      exact hvj.2.1 (hrv ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)
  have hρ_not_R₂ : ρ ∉ v :: R₂ := by
    have hdisj := (List.nodup_append.mp (hEq₂ ▸ hP₂.1.1.nodup)).2.2
    have hρL₂ : ρ ∈ L₂ := by
      have hsucc_le : j.succ ≤ k.castSucc := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hjk)
      rcases eq_or_lt_of_le hsucc_le with heq | hlt_idx
      · have heq' : j.succ = k.castSucc := Fin.ext (Fin.mk.inj heq)
        dsimp [ρ]
        rw [heq']
        exact hρ₁L₂
      · have hρ_mem₂ : ρ ∈ P₂ :=
          (isSuperSimpleNode_iff.mp ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)).2
            P₂ hP₂
        have hk_mem₂ : superSimpleSeq G ι o k.castSucc ∈ P₂ :=
          (isSuperSimpleNode_iff.mp
            ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨k.castSucc, rfl⟩)).2 P₂ hP₂
        have hkL₂ : superSimpleSeq G ι o k.castSucc ∈ L₂ := by
          rcases List.mem_append.mp (hEq₂ ▸ hk_mem₂) with h | h
          · exact h
          · exfalso
            have hvk_not_ss := hvk.2.1
            obtain ⟨_, _, P₂', hP₂', A', M₁', M₂', C', hEqB⟩ := hvk
            have hEqB' :
                P₂' = (A' ++ superSimpleSeq G ι o k.castSucc :: M₁') ++
                  (v :: (M₂' ++ superSimpleSeq G ι o k.succ :: C')) := by
              rw [hEqB]; simp [List.append_assoc]
            have hndB := hP₂'.1.1.nodup
            rw [hEqB'] at hndB
            have hk_not_R' : superSimpleSeq G ι o k.castSucc ∉
                v :: (M₂' ++ superSimpleSeq G ι o k.succ :: C') := fun hmem ↦
              (List.nodup_append.mp hndB).2.2 _ (by simp) _ hmem rfl
            have hk_not_L₂ : superSimpleSeq G ι o k.castSucc ∉ L₂ ++ [v] := by
              intro hmem
              rcases List.mem_append.mp hmem with hL | hv_eq
              · exact hdisj _ hL _ h rfl
              · have heqv : superSimpleSeq G ι o k.castSucc = v := by simpa using hv_eq
                exact hvk_not_ss
                  (heqv ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨k.castSucc, rfl⟩)
            have hchB := hP₂'.1.1.isChain
            rw [hEqB'] at hchB
            exact not_superSimple_of_avoiding_split hne hchA₂ hhdA₂ hltA₂ hk_not_L₂
              (List.isChain_append.mp hchB).2.1 rfl
              (by rw [← hP₂'.1.2.2, hEqB']
                  exact (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)).symm)
              hk_not_R' ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨k.castSucc, rfl⟩)
        obtain ⟨A, B, C, hEqA⟩ := isIOPath_superSimpleSeq_precedes hne hdown hP₂ hlt_idx
        have hlt_ρ_k := idxOf_lt_idxOf_of_append hP₂.1.1.nodup hEqA
        rcases List.mem_append.mp (hEq₂ ▸ hρ_mem₂) with h | h
        · exact h
        · exfalso
          obtain ⟨X, Y, rfl⟩ := List.mem_iff_append.mp hkL₂
          have hEq₂' : P₂ = X ++ superSimpleSeq G ι o k.castSucc :: (Y ++ v :: R₂) := by
            rw [hEq₂]; simp [List.append_assoc]
          have hρ_in_tail : ρ ∈ Y ++ v :: R₂ := by
            rcases List.mem_cons.mp h with rfl | hR₂ <;> simp [*]
          obtain ⟨U, W, hUW⟩ := List.mem_iff_append.mp hρ_in_tail
          have hlt_k_ρ := idxOf_lt_idxOf_of_append hP₂.1.1.nodup
            (L := X) (u := superSimpleSeq G ι o k.castSucc) (M := U) (v := ρ) (R := W)
            (by rw [hEq₂', hUW]; simp [List.append_assoc])
          dsimp [ρ] at hlt_k_ρ
          omega
    intro hmem
    exact hdisj ρ hρL₂ ρ hmem rfl
  exact not_superSimple_of_avoiding_split hne hch₁ hhd₁ hlt₁ hρ_not_L₁ hch₂ hhd₂ hlt₂ hρ_not_R₂
    ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)

/-- The union of `simpleInterval G ι o j` over `j : Fin q` equals
`{v : V | IsSimpleNode G ι o v ∧ ¬ IsSuperSimpleNode G ι o v}`. -/
theorem iUnion_simpleInterval_eq [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) :
    (⋃ j : Fin (superSimpleOrderCount G ι o), simpleInterval G ι o j) =
      {v : V | IsSimpleNode G ι o v ∧ ¬ IsSuperSimpleNode G ι o v} := by
  classical
  ext v
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨hj.1, hj.2.1⟩, fun ⟨hv_simp, hv_not_ss⟩ ↦ ?_⟩
  obtain ⟨P, hP, hvP⟩ := isSimpleNode_iff.mp hv_simp
  let q := superSimpleOrderCount G ι o
  let S : Finset (Fin (q + 1)) :=
    Finset.univ.filter fun k ↦ P.idxOf (superSimpleSeq G ι o k) < P.idxOf v
  have h0_mem : (0 : Fin (q + 1)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, superSimpleSeq_zero hne hdown]
    have hι_ne_v : ι ≠ v := fun h ↦ hv_not_ss (h ▸ isSuperSimpleNode_input hne hdown)
    obtain ⟨L, M, R, hEq⟩ | ⟨L, M, R, hEq⟩ :=
      split_two_of_nodup hP.1.1.nodup (isIOPath_mem_head hP) hvP hι_ne_v
    · exact idxOf_lt_idxOf_of_append hP.1.1.nodup hEq
    · exfalso
      exact (isIOPath_prefix_of_precedes hP hEq).2.2.2.2 rfl
  obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S Fin.val ⟨0, h0_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hkS
  have hk_lt_q : k.val < q := by
    by_contra hge
    have hkval : k.val = q := by omega
    have hkeq : k = ⟨q, Nat.lt_succ_self q⟩ := Fin.ext hkval
    have hko : superSimpleSeq G ι o k = o := hkeq ▸ superSimpleSeq_last hne hdown
    rw [hko] at hkS
    have hv_ne_o : v ≠ o := fun h ↦
      hv_not_ss (h ▸ @isSuperSimpleNode_output _ G ι o hne hdown)
    obtain ⟨L, M, R, hEq⟩ | ⟨L, M, R, hEq⟩ :=
      split_two_of_nodup hP.1.1.nodup hvP (isIOPath_mem_getLast hP) hv_ne_o
    · have := idxOf_lt_idxOf_of_append hP.1.1.nodup hEq
      omega
    · exact (isIOPath_suffix_of_precedes hP hEq).2.2.2.2 rfl
  let j : Fin q := ⟨k.val, hk_lt_q⟩
  have hj_cast : j.castSucc = k := Fin.ext rfl
  have hnot_succ : j.succ ∉ S := fun hmem ↦ by
    have := hkmax j.succ hmem
    simp [j] at this
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_succ
  have hv_ne_succ : v ≠ superSimpleSeq G ι o j.succ := fun h ↦
    hv_not_ss (h ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)
  have hlt_v_succ : P.idxOf v < P.idxOf (superSimpleSeq G ι o j.succ) := by
    have hsucc_mem : superSimpleSeq G ι o j.succ ∈ P :=
      (isSuperSimpleNode_iff.mp ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)).2 P hP
    have hne_idx : P.idxOf v ≠ P.idxOf (superSimpleSeq G ι o j.succ) := fun h ↦ by
      have h1 : P[P.idxOf v]'(List.idxOf_lt_length_iff.mpr hvP) = v :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hvP)
      have h2 : P[P.idxOf (superSimpleSeq G ι o j.succ)]'(List.idxOf_lt_length_iff.mpr hsucc_mem) =
          superSimpleSeq G ι o j.succ :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hsucc_mem)
      exact hv_ne_succ (by rw [← h1, ← h2]; congr 1)
    omega
  refine ⟨j, hv_simp, hv_not_ss, P, hP, ?_⟩
  rw [hj_cast]
  have hk_mem : superSimpleSeq G ι o k ∈ P :=
    (isSuperSimpleNode_iff.mp ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨k, rfl⟩)).2 P hP
  have hk_ne_v : superSimpleSeq G ι o k ≠ v := fun h ↦
    hv_not_ss (h ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨k, rfl⟩)
  rcases split_two_of_nodup hP.1.1.nodup hk_mem hvP hk_ne_v with
    ⟨L, M₁, R₁, hEq₁⟩ | ⟨L, M₁, R₁, hEq₁⟩
  · have hsucc_mem : superSimpleSeq G ι o j.succ ∈ P :=
      (isSuperSimpleNode_iff.mp ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)).2 P hP
    have hEq₁' : P = L ++ superSimpleSeq G ι o k :: (M₁ ++ v :: R₁) := by
      simpa [List.append_assoc] using hEq₁
    have hsucc_in :
        superSimpleSeq G ι o j.succ ∈ L ++ superSimpleSeq G ι o k :: (M₁ ++ v :: R₁) :=
      hEq₁' ▸ hsucc_mem
    simp only [List.mem_append, List.mem_cons] at hsucc_in
    rcases hsucc_in with hL | heq | hM₁ | heq | hR₁
    · exfalso
      obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp hL
      have hlt_succ_k := idxOf_lt_idxOf_of_append hP.1.1.nodup
        (L := A) (u := superSimpleSeq G ι o j.succ) (M := B) (v := superSimpleSeq G ι o k)
        (R := M₁ ++ v :: R₁) (by simpa [List.append_assoc] using hEq₁')
      omega
    · exfalso
      have hlt1 := idxOf_lt_idxOf_of_append hP.1.1.nodup hEq₁
      rw [← heq] at hlt1
      omega
    · exfalso
      obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp hM₁
      have hlt_succ_v := idxOf_lt_idxOf_of_append hP.1.1.nodup
        (L := L ++ superSimpleSeq G ι o k :: A) (u := superSimpleSeq G ι o j.succ) (M := B)
        (v := v) (R := R₁) (by simpa [List.append_assoc] using hEq₁')
      omega
    · exact absurd heq.symm hv_ne_succ
    · obtain ⟨M₂, R₂, rfl⟩ := List.mem_iff_append.mp hR₁
      exact ⟨L, M₁, M₂, R₂, by simpa [List.append_assoc] using hEq₁'⟩
  · exfalso
    have := idxOf_lt_idxOf_of_append hP.1.1.nodup hEq₁
    omega

/-- Along every `ιo`-simple path `P`, any vertex `v ∈ simpleInterval G ι o j` that lies on `P`
appears strictly between `superSimpleSeq G ι o j.castSucc` and `superSimpleSeq G ι o j.succ`. -/
theorem isIOPath_between_of_mem_simpleInterval [Finite V] {G : Digraph V} {ι o : V}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    {j : Fin (superSimpleOrderCount G ι o)} {v : V} (hv : v ∈ simpleInterval G ι o j)
    {P : List V} (hP : IsIOPath G ι o P) (hvP : v ∈ P) :
    ∃ L M₁ M₂ R : List V, P = L ++ superSimpleSeq G ι o j.castSucc ::
      (M₁ ++ v :: (M₂ ++ superSimpleSeq G ι o j.succ :: R)) := by
  obtain ⟨L, M, R, hEq⟩ :=
    isIOPath_superSimpleSeq_precedes hne hdown hP Fin.castSucc_lt_succ
  have hEq' :
      P = L ++ superSimpleSeq G ι o j.castSucc :: (M ++ superSimpleSeq G ι o j.succ :: R) := by
    simpa [List.append_assoc] using hEq
  have hv_in :
      v ∈ L ++ superSimpleSeq G ι o j.castSucc :: (M ++ superSimpleSeq G ι o j.succ :: R) :=
    hEq' ▸ hvP
  simp only [List.mem_append, List.mem_cons] at hv_in
  rcases hv_in with hvL | rfl | hvM | rfl | hvR
  · exfalso
    obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp hvL
    have hP_split : P = (A ++ [v]) ++
        (B ++ superSimpleSeq G ι o j.castSucc :: (M ++ superSimpleSeq G ι o j.succ :: R)) := by
      rw [hEq']; simp [List.append_assoc]
    obtain ⟨P', hP', L', R', hEq', _, _, hlt', hch', hhd', hltR', hρ₁L', _⟩ :=
      between_exists_path_prefix_suffix hv
    let ρ := superSimpleSeq G ι o j.castSucc
    have hnd := hP.1.1.nodup
    rw [hP_split] at hnd
    have hρ_not_left : ρ ∉ A ++ [v] := fun h ↦
      (List.nodup_append.mp hnd).2.2 ρ h ρ (by simp [ρ]) rfl
    have hnd' := hP'.1.1.nodup
    rw [hEq'] at hnd'
    have hρ_not_right : ρ ∉ v :: R' := fun h ↦
      (List.nodup_append.mp hnd').2.2 ρ hρ₁L' ρ h rfl
    have hchain := hP.1.1.isChain
    rw [hP_split] at hchain
    exact not_superSimple_of_avoiding_split hne
      (List.isChain_append.mp hchain).1
      (by rw [← hP.1.2.1, hP_split]
          exact (List.head?_append_of_ne_nil _
            (List.append_ne_nil_of_right_ne_nil _ (by simp))).symm)
      (by simp) hρ_not_left hch' hhd' hltR' hρ_not_right
      ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.castSucc, rfl⟩)
  · exact (hv.2.1 ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.castSucc, rfl⟩)).elim
  · obtain ⟨M₁, M₂, rfl⟩ := List.mem_iff_append.mp hvM
    exact ⟨L, M₁, M₂, R, by simpa [List.append_assoc] using hEq'⟩
  · exact (hv.2.1 ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)).elim
  · exfalso
    obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp hvR
    obtain ⟨P', hP', L', R', hEq', hch', hhd', hlt', _, _, _, _, hρ₂R'⟩ :=
      between_exists_path_prefix_suffix hv
    let ρ := superSimpleSeq G ι o j.succ
    have hnd' := hP'.1.1.nodup
    rw [hEq'] at hnd'
    have hρ_not_left : ρ ∉ L' ++ [v] := by
      intro h
      rcases List.mem_append.mp h with hL' | hv'
      · exact (List.nodup_append.mp hnd').2.2 ρ hL' ρ (List.mem_cons_of_mem v hρ₂R') rfl
      · have hrv : ρ = v := by simpa using hv'
        exact hv.2.1 (hrv ▸ (mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)
    have hP'' : P = (L ++ superSimpleSeq G ι o j.castSucc :: M ++ ρ :: A) ++ (v :: B) := by
      rw [hEq]; simp [List.append_assoc, ρ]
    have hnd'' := hP.1.1.nodup
    rw [hP''] at hnd''
    have hρ_not_right : ρ ∉ v :: B := fun h ↦
      (List.nodup_append.mp hnd'').2.2 ρ (by simp) ρ h rfl
    have hchain := hP.1.1.isChain
    rw [hP''] at hchain
    exact not_superSimple_of_avoiding_split hne hch' hhd' hlt' hρ_not_left
      (List.isChain_append.mp hchain).2.1 rfl
      (by rw [← hP.1.2.2, hP'']
          exact (List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)).symm)
      hρ_not_right ((mem_range_superSimpleSeq_iff hne hdown).mp ⟨j.succ, rfl⟩)

/-- The vertex set `{ρ₁, ρ₂} ∪ {v | IsBetweenSimple G ι o ρ₁ ρ₂ v}` of the super-simple
subnetwork between `ρ₁` and `ρ₂`. -/
@[expose] def superSimpleSubnetworkVertexSet (G : Digraph V) (ι o ρ₁ ρ₂ : V) : Set V :=
  {v : V | v = ρ₁ ∨ v = ρ₂ ∨ IsBetweenSimple G ι o ρ₁ ρ₂ v}

/-- Definitional unfolding of `Dynamics.superSimpleSubnetworkVertexSet`. -/
lemma superSimpleSubnetworkVertexSet_def (G : Digraph V) (ι o ρ₁ ρ₂ : V) :
    superSimpleSubnetworkVertexSet G ι o ρ₁ ρ₂ =
      {v : V | v = ρ₁ ∨ v = ρ₂ ∨ IsBetweenSimple G ι o ρ₁ ρ₂ v} := rfl

/-- Membership characterization for `Dynamics.superSimpleSubnetworkVertexSet`. -/
@[simp, grind =] theorem mem_superSimpleSubnetworkVertexSet_iff {G : Digraph V}
    {ι o ρ₁ ρ₂ v : V} :
    v ∈ superSimpleSubnetworkVertexSet G ι o ρ₁ ρ₂ ↔
      v = ρ₁ ∨ v = ρ₂ ∨ IsBetweenSimple G ι o ρ₁ ρ₂ v := .rfl

/-- The super-simple subnetwork `L(ρ₁, ρ₂)` induced by `G` on
`superSimpleSubnetworkVertexSet G ι o ρ₁ ρ₂`. -/
@[expose] def superSimpleSubnetwork (G : Digraph V) (ι o ρ₁ ρ₂ : V) :
    Digraph (superSimpleSubnetworkVertexSet G ι o ρ₁ ρ₂) :=
  G.induce (superSimpleSubnetworkVertexSet G ι o ρ₁ ρ₂)

/-- Definitional unfolding of `Dynamics.superSimpleSubnetwork`. -/
lemma superSimpleSubnetwork_def (G : Digraph V) (ι o ρ₁ ρ₂ : V) :
    superSimpleSubnetwork G ι o ρ₁ ρ₂ =
      G.induce (superSimpleSubnetworkVertexSet G ι o ρ₁ ρ₂) := rfl

/-- Adjacency characterization for `Dynamics.superSimpleSubnetwork`. -/
@[simp, grind =] theorem superSimpleSubnetwork_adj {G : Digraph V} {ι o ρ₁ ρ₂ : V}
    {u v : superSimpleSubnetworkVertexSet G ι o ρ₁ ρ₂} :
    (superSimpleSubnetwork G ι o ρ₁ ρ₂).Adj u v ↔ G.Adj u.val v.val := Digraph.induce_adj

end SuperSimpleOrder

/-! ### Section 2: Appendage Components, No-Cycle Condition, and Structural Subnetworks -/

section AppendageAndStructural
variable {V : Type*}

/-- The set of appendage nodes of `(G, ι, o)` (vertices lying on no `ιo`-simple path). -/
@[expose] def appendageVertexSet (G : Digraph V) (ι o : V) : Set V :=
  {v : V | IsAppendageNode G ι o v}

/-- Definitional unfolding of `Dynamics.appendageVertexSet`. -/
lemma appendageVertexSet_def (G : Digraph V) (ι o : V) :
    appendageVertexSet G ι o = {v : V | IsAppendageNode G ι o v} := rfl

/-- Membership characterization for `Dynamics.appendageVertexSet`. -/
@[simp, grind =] theorem mem_appendageVertexSet_iff {G : Digraph V} {ι o v : V} :
    v ∈ appendageVertexSet G ι o ↔ IsAppendageNode G ι o v := .rfl

/-- The appendage subnetwork `A_G = G.induce (appendageVertexSet G ι o)`. -/
@[expose] def appendageSubnetwork (G : Digraph V) (ι o : V) :
    Digraph (appendageVertexSet G ι o) :=
  G.induce (appendageVertexSet G ι o)

/-- Definitional unfolding of `Dynamics.appendageSubnetwork`. -/
lemma appendageSubnetwork_def (G : Digraph V) (ι o : V) :
    appendageSubnetwork G ι o = G.induce (appendageVertexSet G ι o) := rfl

/-- Adjacency characterization for `Dynamics.appendageSubnetwork`. -/
@[simp, grind =] theorem appendageSubnetwork_adj {G : Digraph V} {ι o : V}
    {u v : appendageVertexSet G ι o} :
    (appendageSubnetwork G ι o).Adj u v ↔ G.Adj u.val v.val := Digraph.induce_adj

/-- Appendage path components of `(G, ι, o)`: strongly connected components of
`appendageSubnetwork G ι o`. -/
abbrev AppendageComponent (G : Digraph V) (ι o : V) : Type _ :=
  Digraph.SCC (appendageSubnetwork G ι o)

/-- The ambient vertex set in `V` of an appendage component `K : AppendageComponent G ι o`. -/
@[expose] def AppendageComponent.vertexSet {G : Digraph V} {ι o : V}
    (K : AppendageComponent G ι o) : Set V :=
  {v : V | ∃ hv : v ∈ appendageVertexSet G ι o, (⟨v, hv⟩ : appendageVertexSet G ι o) ∈ K.carrier}

/-- Definitional unfolding of `Dynamics.AppendageComponent.vertexSet`. -/
lemma AppendageComponent.vertexSet_def {G : Digraph V} {ι o : V}
    (K : AppendageComponent G ι o) :
    K.vertexSet =
      {v : V | ∃ hv : v ∈ appendageVertexSet G ι o,
        (⟨v, hv⟩ : appendageVertexSet G ι o) ∈ K.carrier} := rfl

/-- Membership characterization for `Dynamics.AppendageComponent.vertexSet`. -/
@[simp, grind =] theorem AppendageComponent.mem_vertexSet_iff {G : Digraph V} {ι o : V}
    {K : AppendageComponent G ι o} {v : V} :
    v ∈ K.vertexSet ↔
      ∃ hv : v ∈ appendageVertexSet G ι o, (⟨v, hv⟩ : appendageVertexSet G ι o) ∈ K.carrier := .rfl

/-- Subtype membership characterization for `Dynamics.AppendageComponent.vertexSet`. -/
theorem AppendageComponent.coe_mem_vertexSet_iff {G : Digraph V} {ι o : V}
    {K : AppendageComponent G ι o} (v : appendageVertexSet G ι o) :
    v.val ∈ K.vertexSet ↔ v ∈ K.carrier :=
  ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨v.property, hv⟩⟩

/-- Every vertex of `K.vertexSet` is an appendage node. -/
theorem AppendageComponent.vertexSet_subset {G : Digraph V} {ι o : V}
    (K : AppendageComponent G ι o) : K.vertexSet ⊆ appendageVertexSet G ι o :=
  fun _ ⟨hv, _⟩ ↦ hv

/-- Every appendage component has a nonempty vertex set in `V`. -/
theorem AppendageComponent.vertexSet_nonempty {G : Digraph V} {ι o : V}
    (K : AppendageComponent G ι o) : K.vertexSet.Nonempty :=
  let ⟨v, hv⟩ := K.carrier_nonempty
  ⟨v.val, v.property, hv⟩

/-- Distinct appendage components have disjoint vertex sets in `V`. -/
theorem AppendageComponent.pairwise_disjoint_vertexSet (G : Digraph V) (ι o : V) :
    Pairwise (fun K₁ K₂ : AppendageComponent G ι o ↦ Disjoint K₁.vertexSet K₂.vertexSet) := by
  intro K₁ K₂ hne
  rw [Set.disjoint_left]
  rintro v ⟨hv₁, h1⟩ ⟨_, h2⟩
  exact (Digraph.SCC.disjoint_carrier_of_ne hne).le_bot ⟨h1, h2⟩

/-- The union of `K.vertexSet` over all appendage components equals `appendageVertexSet G ι o`. -/
@[simp] theorem AppendageComponent.iUnion_vertexSet_eq (G : Digraph V) (ι o : V) :
    (⋃ K : AppendageComponent G ι o, K.vertexSet) = appendageVertexSet G ι o := by
  ext v
  simp only [Set.mem_iUnion, AppendageComponent.mem_vertexSet_iff]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨(appendageSubnetwork G ι o).toSCC ⟨v, hv⟩, hv, rfl⟩⟩

/-- The complementary subnetwork `C_P` obtained by deleting the vertices of `P` from `G`. -/
@[expose] def complementarySubnetwork (G : Digraph V) (P : List V) : Digraph {v : V // v ∉ P} :=
  G.induce {v : V | v ∉ P}

/-- Definitional unfolding of `Dynamics.complementarySubnetwork`. -/
lemma complementarySubnetwork_def (G : Digraph V) (P : List V) :
    complementarySubnetwork G P = G.induce {v : V | v ∉ P} := rfl

/-- Adjacency characterization for `Dynamics.complementarySubnetwork`. -/
@[simp, grind =] theorem complementarySubnetwork_adj {G : Digraph V} {P : List V}
    {u v : {v : V // v ∉ P}} :
    (complementarySubnetwork G P).Adj u v ↔ G.Adj u.val v.val := Digraph.induce_adj

/-- An appendage component `K` satisfies the no-cycle condition if for every `ιo`-simple path
`P`, no directed cycle in `complementarySubnetwork G P` meets both `K` and its complement. -/
@[expose] def SatisfiesNoCycleCondition (G : Digraph V) (ι o : V)
    (K : AppendageComponent G ι o) : Prop :=
  ∀ P : List V, IsIOPath G ι o P →
    ∀ C : List {v : V // v ∉ P}, (complementarySubnetwork G P).IsDirectedCycle C →
      (∃ x ∈ C, x.val ∈ K.vertexSet) → (∃ y ∈ C, y.val ∉ K.vertexSet) → False

/-- Definitional unfolding of `Dynamics.SatisfiesNoCycleCondition`. -/
lemma satisfiesNoCycleCondition_def (G : Digraph V) (ι o : V)
    (K : AppendageComponent G ι o) :
    SatisfiesNoCycleCondition G ι o K =
      (∀ P : List V, IsIOPath G ι o P →
        ∀ C : List {v : V // v ∉ P}, (complementarySubnetwork G P).IsDirectedCycle C →
          (∃ x ∈ C, x.val ∈ K.vertexSet) → (∃ y ∈ C, y.val ∉ K.vertexSet) → False) := rfl

/-- Characterization of `Dynamics.SatisfiesNoCycleCondition`. -/
@[simp, grind =] theorem satisfiesNoCycleCondition_iff {G : Digraph V} {ι o : V}
    {K : AppendageComponent G ι o} :
    SatisfiesNoCycleCondition G ι o K ↔
      ∀ P : List V, IsIOPath G ι o P →
        ∀ C : List {v : V // v ∉ P}, (complementarySubnetwork G P).IsDirectedCycle C →
          (∃ x ∈ C, x.val ∈ K.vertexSet) → (∃ y ∈ C, y.val ∉ K.vertexSet) → False := .rfl

/-- The structural vertex set of `(G, ι, o)`: all simple nodes together with all appendage
components violating the no-cycle condition. -/
@[expose] def structuralVertexSet (G : Digraph V) (ι o : V) : Set V :=
  {v : V | IsSimpleNode G ι o v ∨
    ∃ K : AppendageComponent G ι o, ¬ SatisfiesNoCycleCondition G ι o K ∧ v ∈ K.vertexSet}

/-- Definitional unfolding of `Dynamics.structuralVertexSet`. -/
lemma structuralVertexSet_def (G : Digraph V) (ι o : V) :
    structuralVertexSet G ι o =
      {v : V | IsSimpleNode G ι o v ∨
        ∃ K : AppendageComponent G ι o, ¬ SatisfiesNoCycleCondition G ι o K ∧ v ∈ K.vertexSet} :=
  rfl

/-- Membership characterization for `Dynamics.structuralVertexSet`. -/
@[simp, grind =] theorem mem_structuralVertexSet_iff {G : Digraph V} {ι o v : V} :
    v ∈ structuralVertexSet G ι o ↔
      IsSimpleNode G ι o v ∨
        ∃ K : AppendageComponent G ι o, ¬ SatisfiesNoCycleCondition G ι o K ∧ v ∈ K.vertexSet :=
  .rfl

/-- The structural subnetwork of `(G, ι, o)`, induced on `structuralVertexSet G ι o`. -/
@[expose] def structuralSubnetwork (G : Digraph V) (ι o : V) :
    Digraph (structuralVertexSet G ι o) :=
  G.induce (structuralVertexSet G ι o)

/-- Definitional unfolding of `Dynamics.structuralSubnetwork`. -/
lemma structuralSubnetwork_def (G : Digraph V) (ι o : V) :
    structuralSubnetwork G ι o = G.induce (structuralVertexSet G ι o) := rfl

/-- Adjacency characterization for `Dynamics.structuralSubnetwork`. -/
@[simp, grind =] theorem structuralSubnetwork_adj {G : Digraph V} {ι o : V}
    {u v : structuralVertexSet G ι o} :
    (structuralSubnetwork G ι o).Adj u v ↔ G.Adj u.val v.val := Digraph.induce_adj

end AppendageAndStructural

end Dynamics

