module

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.Toughness.Basic
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# 1-Toughness and the Hamiltonian Vertex-Cut Component Bound

This module develops the theory of 1-tough simple graphs (`PaperLib.SimpleGraph.IsOneTough`),
factored onto `SimpleGraph.IsTough` (`PaperLib.Combinatorics.SimpleGraph.Toughness.Basic`),
Chvátal's necessary condition for Hamiltonicity asserting that deleting any nonempty proper vertex
cut `S` leaves at most `|S|` connected components (`c(G - S) ≤ |S|`), component-count lower bounds
from anti-complete independent subsets, minimum-degree and connectivity consequences, and concrete
witnesses on canonical `SimpleGraph` carriers under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.IsOneTough`: a simple graph `G` on `V` is 1-tough if `V` is finite and
  either `G.IsTough 1` or `Nat.card V = 2` (equivalently, `V` is finite and every nonempty proper
  vertex cut `S` leaves at most `S.ncard` connected components in `G.induce Sᶜ`).

## Main results

* `PaperLib.SimpleGraph.isOneTough_def`, `PaperLib.SimpleGraph.isOneTough_iff`,
  `PaperLib.SimpleGraph.IsOneTough.card_connectedComponent_induce_compl_le`,
  `PaperLib.SimpleGraph.IsOneTough.finite`,
  `PaperLib.SimpleGraph.isOneTough_of_isTough_one`,
  `PaperLib.SimpleGraph.IsOneTough.isTough_one_of_preconnected`,
  `PaperLib.SimpleGraph.IsOneTough.isTough_one_of_three_le_natCard`,
  `PaperLib.SimpleGraph.isOneTough_iff_isTough_one_of_three_le_natCard`,
  `PaperLib.SimpleGraph.IsOneTough.of_subsingleton`, `PaperLib.SimpleGraph.IsOneTough.of_iso`,
  `PaperLib.SimpleGraph.Iso.isOneTough_iff`, `PaperLib.SimpleGraph.IsOneTough.mono`,
  `PaperLib.SimpleGraph.isOneTough_top`:
  foundational invariance, monotonicity, finiteness, complete-graph laws, and equivalence with
  `SimpleGraph.IsTough · 1` on `3 ≤ Nat.card V` (or preconnected graphs).
* `PaperLib.SimpleGraph.Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le_ncard`,
  `PaperLib.SimpleGraph.IsHamiltonian.card_connectedComponent_induce_compl_le_ncard`,
  `PaperLib.SimpleGraph.IsHamiltonian.isOneTough`,
  `PaperLib.SimpleGraph.not_isHamiltonian_of_ncard_lt_card_connectedComponent`,
  `PaperLib.SimpleGraph.not_exists_isHamiltonianCycle_of_ncard_lt_card_connectedComponent`,
  `PaperLib.SimpleGraph.isOneTough_cycleGraph`:
  the Hamiltonian vertex-cut component bound `c(G - S) ≤ |S|` (deduced from
  `SimpleGraph.IsHamiltonian.isTough_one`), non-Hamiltonicity obstructions, and 1-toughness of
  all cycle graphs.
* `PaperLib.SimpleGraph.IsIndepSet.ncard_le_card_connectedComponent_induce`,
  `PaperLib.SimpleGraph.IsIndepSet.ncard_add_one_le_card_connectedComponent_induce`,
  `PaperLib.SimpleGraph.IsIndepSet.not_isOneTough_of_compl`,
  `PaperLib.SimpleGraph.IsIndepSet.not_isOneTough_of_compl_ssubset`,
  `PaperLib.SimpleGraph.IsOneTough.connected_of_three_le_natCard`,
  `PaperLib.SimpleGraph.not_isOneTough_bot_of_three_le_natCard`,
  `PaperLib.SimpleGraph.IsOneTough.two_le_ncard_neighborSet`,
  `PaperLib.SimpleGraph.IsOneTough.two_le_degree`:
  component-count lower bounds from anti-complete independent subsets, connectivity, and the
  minimum-degree-`2` bound for 1-tough graphs on at least three vertices.
* `PaperLib.SimpleGraph.not_isOneTough_k23Graph`,
  `PaperLib.SimpleGraph.isOneTough_chvatalFiveGraph`,
  `PaperLib.SimpleGraph.isOneTough_pathGraph_iff`,
  `PaperLib.SimpleGraph.not_isOneTough_pathGraph_three`:
  concrete `[Nontrivial]` witnesses and the complete 1-toughness classification of path graphs.

## References

* V. Chvátal, *Tough graphs and Hamiltonian circuits*, Discrete Math. 5 (1973), no. 3, 215–228,
  doi:10.1016/0012-365x(73)90138-6.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007, doi:10.1007/978-1-84628-970-5.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  doi:10.1007/978-3-662-53622-3.
* Ravi Ranjan, Shubh N. Singh, *On prime coprime graphs of certain finite groups*,
  arXiv:2507.15993 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open SimpleGraph

namespace SimpleGraph

/-! ### 1. 1-Toughness and Basic Structural Laws -/

section OneTough

variable {V W : Type*}

/-- A simple graph `G` is **1-tough** if its vertex type `V` is finite and deleting any nonempty
proper vertex cut `S` leaves at most `S.ncard` connected components in `G.induce Sᶜ` (factored via
`SimpleGraph.IsTough G 1 ∨ Nat.card V = 2`). -/
@[expose]
def IsOneTough (G : SimpleGraph V) : Prop :=
  Finite V ∧ (G.IsTough 1 ∨ Nat.card V = 2)

/-- Every 1-tough graph has finitely many vertices. -/
theorem IsOneTough.finite {G : SimpleGraph V} (hG : IsOneTough G) : Finite V :=
  hG.1

/-- Every finite `1`-tough graph in the sense of `SimpleGraph.IsTough` is `IsOneTough`. -/
theorem isOneTough_of_isTough_one [Finite V] {G : SimpleGraph V} (hG : G.IsTough 1) :
    IsOneTough G :=
  ⟨‹Finite V›, Or.inl hG⟩

private lemma connected_of_cut_le_of_three_le_natCard [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V)
    (hcut : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard) :
    G.Connected := by
  have hne : Nonempty V := by
    rw [← Finite.card_pos_iff]
    omega
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, hne⟩
  by_contra hnreach
  have hsub : ¬ Set.univ ⊆ ({u, v} : Set V) := fun hsub ↦ by
    have hle : Nat.card V ≤ ({u, v} : Set V).ncard := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard hsub
    have h2 : ({u, v} : Set V).ncard ≤ 2 :=
      (Set.ncard_insert_le u {v}).trans (by simp)
    omega
  rw [Set.not_subset] at hsub
  obtain ⟨w, -, hw⟩ := hsub
  have huw : u ∈ ({w}ᶜ : Set V) := fun h ↦ hw (Or.inl (Set.mem_singleton_iff.mp h).symm)
  have hvw : v ∈ ({w}ᶜ : Set V) := fun h ↦ hw (Or.inr (Set.mem_singleton_iff.mp h).symm)
  have hS : ({w} : Set V).Nonempty := ⟨w, rfl⟩
  have hSc : ({w}ᶜ : Set V).Nonempty := ⟨u, huw⟩
  have hneComp : (G.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨u, huw⟩ ≠
      (G.induce ({w}ᶜ : Set V)).connectedComponentMk ⟨v, hvw⟩ := by
    intro heq
    exact hnreach ((ConnectedComponent.exact heq).map (Embedding.induce ({w}ᶜ : Set V)).toHom)
  have : Nontrivial (G.induce ({w}ᶜ : Set V)).ConnectedComponent := ⟨⟨_, _, hneComp⟩⟩
  have hlt : 1 < Nat.card (G.induce ({w}ᶜ : Set V)).ConnectedComponent := Finite.one_lt_card
  have hle := hcut {w} hS hSc
  rw [Set.ncard_singleton] at hle
  omega

private def induceComplEmptyIso {V : Type*} (G : SimpleGraph V) :
    G.induce (∅ : Set V)ᶜ ≃g G where
  toEquiv := ⟨fun x ↦ x.val, fun x ↦ ⟨x, Set.notMem_empty x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  map_rel_iff' := Iff.rfl

-- `@[simp]` omitted so `isOneTough_top` remains in `simpNF`.
/-- Logical characterization of `PaperLib.SimpleGraph.IsOneTough`. -/
@[grind =]
theorem isOneTough_iff (G : SimpleGraph V) :
    IsOneTough G ↔ Finite V ∧ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard := by
  constructor
  · rintro ⟨hfin, ht | h2⟩
    · refine ⟨hfin, fun S hS _ ↦ ?_⟩
      by_cases hc2 : 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent
      · have hle := (_root_.SimpleGraph.isTough_iff.mp ht) S hc2
        rw [one_mul] at hle
        exact_mod_cast hle
      · have := hS.ncard_pos
        omega
    · refine ⟨hfin, fun S hS hSc ↦ ?_⟩
      have hsum := Set.ncard_add_ncard_compl S
      have := hS.ncard_pos
      have := hSc.ncard_pos
      have hle := (Nat.card_le_card_of_surjective (G.induce Sᶜ).connectedComponentMk
        Quot.mk_surjective).trans_eq (Nat.card_coe_set_eq Sᶜ)
      omega
  · rintro ⟨hfin, hcut⟩
    refine ⟨hfin, ?_⟩
    rcases lt_trichotomy (Nat.card V) 2 with hlt | h2 | hgt
    · left
      rw [_root_.SimpleGraph.isTough_iff]
      intro S hc
      have hle := (Nat.card_le_card_of_surjective (G.induce Sᶜ).connectedComponentMk
        Quot.mk_surjective).trans_eq (Nat.card_coe_set_eq Sᶜ)
      have hle2 := Set.ncard_le_ncard (Set.subset_univ Sᶜ)
      rw [Set.ncard_univ] at hle2
      omega
    · exact Or.inr h2
    · left
      have hconn := connected_of_cut_le_of_three_le_natCard (by omega) hcut
      rw [_root_.SimpleGraph.isTough_iff]
      intro S hc
      rw [one_mul]
      have hSc : Sᶜ.Nonempty := by
        rw [← Set.ne_empty_iff_nonempty]
        rintro hSc_eq
        have hle := (Nat.card_le_card_of_surjective (G.induce Sᶜ).connectedComponentMk
          Quot.mk_surjective).trans_eq (Nat.card_coe_set_eq Sᶜ)
        rw [hSc_eq, Set.ncard_empty] at hle
        rw [hSc_eq] at hc
        omega
      have hS : S.Nonempty := by
        rw [← Set.ne_empty_iff_nonempty]
        rintro rfl
        have hconn' : (G.induce (∅ : Set V)ᶜ).Connected :=
          (induceComplEmptyIso G).symm.connected_iff.mp hconn
        have h1 := card_connectedComponent_eq_one_iff.mpr hconn'
        omega
      exact_mod_cast hcut S hS hSc

/-- Propositional equality characterization of `PaperLib.SimpleGraph.IsOneTough` in terms of
nonempty proper vertex cuts. -/
theorem isOneTough_def (G : SimpleGraph V) :
    IsOneTough G = (Finite V ∧ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty →
      Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard) :=
  propext (isOneTough_iff G)

/-- Applying 1-toughness to a nonempty proper vertex cut `S` yields the component bound
`Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard`. -/
theorem IsOneTough.card_connectedComponent_induce_compl_le {G : SimpleGraph V}
    (hG : IsOneTough G) {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard :=
  ((isOneTough_iff G).mp hG).2 S hS hSc

/-- A preconnected `IsOneTough` graph is `1`-tough in the sense of `SimpleGraph.IsTough`. -/
theorem IsOneTough.isTough_one_of_preconnected {G : SimpleGraph V} (hG : IsOneTough G)
    (hpre : G.Preconnected) : G.IsTough 1 := by
  have : Finite V := hG.finite
  rcases hG.2 with ht | _
  · exact ht
  · rw [_root_.SimpleGraph.isTough_iff]
    intro S hc
    rw [one_mul]
    have hSc : Sᶜ.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      rintro hSc_eq
      have hle := (Nat.card_le_card_of_surjective (G.induce Sᶜ).connectedComponentMk
        Quot.mk_surjective).trans_eq (Nat.card_coe_set_eq Sᶜ)
      rw [hSc_eq, Set.ncard_empty] at hle
      rw [hSc_eq] at hc
      omega
    have hS : S.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      rintro rfl
      have hpre' : (G.induce (∅ : Set V)ᶜ).Preconnected :=
        fun x y ↦ (hpre x.val y.val).map (induceComplEmptyIso G).symm.toHom
      have hle := Finite.card_le_one_iff_subsingleton.mpr hpre'.subsingleton_connectedComponent
      omega
    exact_mod_cast hG.card_connectedComponent_induce_compl_le hS hSc

/-- On at least three vertices, `IsOneTough G` implies `G.IsTough 1`. -/
theorem IsOneTough.isTough_one_of_three_le_natCard {G : SimpleGraph V} (hG : IsOneTough G)
    (hcard : 3 ≤ Nat.card V) : G.IsTough 1 := by
  rcases hG.2 with ht | h2
  · exact ht
  · omega

/-- On at least three vertices, `PaperLib.SimpleGraph.IsOneTough G` holds if and only if `V` is
finite and `G.IsTough 1`. -/
theorem isOneTough_iff_isTough_one_of_three_le_natCard {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) : IsOneTough G ↔ Finite V ∧ G.IsTough 1 :=
  ⟨fun hG ↦ ⟨hG.finite, hG.isTough_one_of_three_le_natCard hcard⟩,
    fun ⟨_, ht⟩ ↦ isOneTough_of_isTough_one ht⟩

/-- Every graph on a subsingleton vertex type (including empty and single-vertex graphs) is
vacuously 1-tough, since `V` is finite and no vertex subset has both `S.Nonempty` and
`Sᶜ.Nonempty`. -/
@[nontriviality]
theorem IsOneTough.of_subsingleton [Subsingleton V] (G : SimpleGraph V) : IsOneTough G :=
  (isOneTough_iff G).mpr ⟨Finite.of_subsingleton, fun _ hS hSc ↦ by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨y, hy⟩ := hSc
    exact False.elim (hy (Subsingleton.elim x y ▸ hx))⟩

/-- 1-toughness transfers forward along a graph isomorphism. -/
theorem IsOneTough.of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsOneTough G) (e : G ≃g H) : IsOneTough H := by
  have : Finite V := hG.finite
  refine ⟨Finite.of_equiv V e.toEquiv, ?_⟩
  rcases hG.2 with ht | h2
  · exact Or.inl (e.isTough_iff.mp ht)
  · exact Or.inr ((Nat.card_congr e.toEquiv).symm.trans h2)

/-- Graph isomorphisms preserve and reflect 1-toughness. -/
theorem Iso.isOneTough_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsOneTough G ↔ IsOneTough H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- 1-toughness is upward monotone in the spanning subgraph order: adding edges preserves
1-toughness. -/
@[gcongr]
theorem IsOneTough.mono {G H : SimpleGraph V} (hGH : G ≤ H) (hG : IsOneTough G) :
    IsOneTough H := by
  have : Finite V := hG.finite
  refine ⟨this, ?_⟩
  rcases hG.2 with ht | h2
  · exact Or.inl (ht.mono zero_le_one hGH)
  · exact Or.inr h2

/-- Every complete graph on a finite vertex type is 1-tough. -/
@[simp]
theorem isOneTough_top [Finite V] : IsOneTough (⊤ : SimpleGraph V) :=
  isOneTough_of_isTough_one (isTough_top 1)

end OneTough

/-! ### 2. Hamiltonian Vertex-Cut Component Bound -/

section HamiltonianCutBound

/-- **Hamiltonian cycle vertex-cut component bound**: deleting any nonempty proper vertex cut `S`
from a graph admitting a Hamiltonian cycle leaves at most `S.ncard` connected components. -/
theorem Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le_ncard
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a : V} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard := by
  have : Finite V := hp.finite
  exact (isOneTough_of_isTough_one hp.isTough_one).card_connectedComponent_induce_compl_le hS hSc

/-- Every finite Hamiltonian graph is 1-tough (Chvátal's necessary condition). -/
theorem IsHamiltonian.isOneTough {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsHamiltonian) : IsOneTough G :=
  isOneTough_of_isTough_one hG.isTough_one

/-- **Hamiltonian vertex-cut component bound**: deleting any nonempty proper vertex cut `S` from
a finite Hamiltonian graph leaves at most `S.ncard` connected components. -/
theorem IsHamiltonian.card_connectedComponent_induce_compl_le_ncard
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsHamiltonian)
    {S : Set V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard :=
  (IsHamiltonian.isOneTough hG).card_connectedComponent_induce_compl_le hS hSc

/-- If deleting a nonempty proper vertex cut `S` leaves strictly more than `S.ncard` connected
components, then `G` is not Hamiltonian. -/
theorem not_isHamiltonian_of_ncard_lt_card_connectedComponent
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hlt : S.ncard < Nat.card (G.induce Sᶜ).ConnectedComponent) : ¬ G.IsHamiltonian :=
  fun hG ↦ absurd (IsHamiltonian.card_connectedComponent_induce_compl_le_ncard hG hS hSc)
    (not_le_of_gt hlt)

/-- If deleting a nonempty proper vertex cut `S` leaves strictly more than `S.ncard` connected
components, then `G` contains no Hamiltonian cycle. -/
theorem not_exists_isHamiltonianCycle_of_ncard_lt_card_connectedComponent
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hlt : S.ncard < Nat.card (G.induce Sᶜ).ConnectedComponent) :
    ¬ ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle := by
  rintro ⟨a, p, hp⟩
  exact absurd (Walk.IsHamiltonianCycle.card_connectedComponent_induce_compl_le_ncard hp hS hSc)
    (not_le_of_gt hlt)

/-- Every cycle graph `cycleGraph n` (`n : ℕ`) is 1-tough. -/
theorem isOneTough_cycleGraph (n : ℕ) : IsOneTough (cycleGraph n) := by
  rcases Nat.lt_trichotomy n 2 with hn | rfl | hn
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact IsOneTough.of_subsingleton _
  · have htop : cycleGraph 2 = ⊤ := by
      ext u v
      fin_cases u <;> fin_cases v <;> decide
    rw [htop]
    exact isOneTough_top
  · exact IsHamiltonian.isOneTough (isHamiltonian_cycleGraph (by omega))

end HamiltonianCutBound

/-! ### 3. Component-Count Lower Bounds and Minimum-Degree Consequences -/

section AntiCompleteIndependent

variable {V : Type*}

private lemma isIndepSet_antiComplete_eq_of_reachable {G : SimpleGraph V} {U I : Set V}
    (hI : G.IsIndepSet I) (hIU : I ⊆ U) (hanti : G.IsAntiCompleteBetween I (U \ I))
    {x : I} {z : U} (hreach : (G.induce U).Reachable ⟨x.val, hIU x.property⟩ z) :
    z.val = x.val := by
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => rfl
  | @cons _ y _ hadj _ =>
    exfalso
    have hadjG : G.Adj x.val y.val := hadj
    by_cases hyI : y.val ∈ I
    · exact hI x.property hyI (G.ne_of_adj hadjG) hadjG
    · exact hanti x.property ⟨y.property, hyI⟩ hadjG

private lemma isIndepSet_antiComplete_mk_injective {G : SimpleGraph V} {U I : Set V}
    (hI : G.IsIndepSet I) (hIU : I ⊆ U) (hanti : G.IsAntiCompleteBetween I (U \ I)) :
    Function.Injective (fun x : I ↦ (G.induce U).connectedComponentMk ⟨x.val, hIU x.property⟩) :=
  fun _ _ hxy ↦ Subtype.ext
    (isIndepSet_antiComplete_eq_of_reachable hI hIU hanti (ConnectedComponent.exact hxy)).symm

/-- **Component lower bound from an anti-complete independent subset**: if `I ⊆ U` is an
independent set in `G` with no edges to `U \ I` in a finite graph, then `G.induce U` has at
least `I.ncard` connected components (each vertex of `I` forms an isolated component). -/
theorem IsIndepSet.ncard_le_card_connectedComponent_induce [Finite V] {G : SimpleGraph V}
    {U I : Set V} (hI : G.IsIndepSet I) (hIU : I ⊆ U) (hanti : G.IsAntiCompleteBetween I (U \ I)) :
    I.ncard ≤ Nat.card (G.induce U).ConnectedComponent := by
  simpa only [Nat.card_coe_set_eq] using
    Nat.card_le_card_of_injective _ (isIndepSet_antiComplete_mk_injective hI hIU hanti)

/-- **Strict component lower bound with an extra vertex**: under the hypotheses of
`PaperLib.SimpleGraph.IsIndepSet.ncard_le_card_connectedComponent_induce`, if in addition
`(U \ I).Nonempty`, then `G.induce U` has at least `I.ncard + 1` connected components. -/
theorem IsIndepSet.ncard_add_one_le_card_connectedComponent_induce [Finite V] {G : SimpleGraph V}
    {U I : Set V} (hI : G.IsIndepSet I) (hIU : I ⊆ U) (hanti : G.IsAntiCompleteBetween I (U \ I))
    (hne : (U \ I).Nonempty) :
    I.ncard + 1 ≤ Nat.card (G.induce U).ConnectedComponent := by
  obtain ⟨u₀, hu₀U, hu₀I⟩ := hne
  let C₀ : (G.induce U).ConnectedComponent := (G.induce U).connectedComponentMk ⟨u₀, hu₀U⟩
  let f : I → (G.induce U).ConnectedComponent :=
    fun x ↦ (G.induce U).connectedComponentMk ⟨x.val, hIU x.property⟩
  have hdisj : ∀ x : I, f x ≠ C₀ := fun x hx ↦ by
    have heq : u₀ = x.val :=
      isIndepSet_antiComplete_eq_of_reachable hI hIU hanti (ConnectedComponent.exact hx)
    rw [heq] at hu₀I
    exact hu₀I x.property
  have hf_inj := isIndepSet_antiComplete_mk_injective hI hIU hanti
  let g : Option I → (G.induce U).ConnectedComponent := fun o ↦ Option.elim o C₀ f
  have hg_inj : Function.Injective g := by
    rintro (x | x) (y | y) hxy
    · rfl
    · exact absurd hxy.symm (hdisj y)
    · exact absurd hxy (hdisj x)
    · exact congrArg Option.some (hf_inj hxy)
  have hle := Nat.card_le_card_of_injective g hg_inj
  rwa [Finite.card_option, Nat.card_coe_set_eq] at hle

/-- If `I ⊆ Sᶜ` is an independent set anti-complete to `Sᶜ \ I` with `S.ncard < I.ncard`
(and `S` is nonempty on a finite vertex type), then `G` is not 1-tough. -/
theorem IsIndepSet.not_isOneTough_of_compl [Finite V] {G : SimpleGraph V} {S I : Set V}
    (hI : G.IsIndepSet I) (hS : S.Nonempty) (hISc : I ⊆ Sᶜ)
    (hanti : G.IsAntiCompleteBetween I (Sᶜ \ I)) (hlt : S.ncard < I.ncard) :
    ¬ IsOneTough G := by
  intro hG
  have hI_ne : I.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hSc : Sᶜ.Nonempty := hI_ne.mono hISc
  have h1 := IsIndepSet.ncard_le_card_connectedComponent_induce hI hISc hanti
  have h2 := hG.card_connectedComponent_induce_compl_le hS hSc
  omega

/-- If `I ⊆ Sᶜ` is an independent set anti-complete to `Sᶜ \ I` with `(Sᶜ \ I).Nonempty` and
`S.ncard ≤ I.ncard` (and `S` is nonempty on a finite vertex type), then `G` is not 1-tough. -/
theorem IsIndepSet.not_isOneTough_of_compl_ssubset [Finite V] {G : SimpleGraph V} {S I : Set V}
    (hI : G.IsIndepSet I) (hS : S.Nonempty) (hISc : I ⊆ Sᶜ)
    (hanti : G.IsAntiCompleteBetween I (Sᶜ \ I)) (hne : (Sᶜ \ I).Nonempty)
    (hle : S.ncard ≤ I.ncard) : ¬ IsOneTough G := by
  intro hG
  have h1 := IsIndepSet.ncard_add_one_le_card_connectedComponent_induce hI hISc hanti hne
  obtain ⟨u₀, hu₀, -⟩ := hne
  have h2 := hG.card_connectedComponent_induce_compl_le hS ⟨u₀, hu₀⟩
  omega

section

variable {G : SimpleGraph V}

/-- Every 1-tough graph on at least three vertices is connected. -/
theorem IsOneTough.connected_of_three_le_natCard (hcard : 3 ≤ Nat.card V)
    (hG : IsOneTough G) : G.Connected := by
  have : Finite V := hG.finite
  have : Nonempty V := Finite.card_pos_iff.mp (by omega)
  exact (hG.isTough_one_of_three_le_natCard hcard).connected zero_lt_one

/-- No edgeless graph `⊥` on at least three vertices is 1-tough. -/
theorem not_isOneTough_bot_of_three_le_natCard (hcard : 3 ≤ Nat.card V) :
    ¬ IsOneTough (⊥ : SimpleGraph V) := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  intro hbot
  have hconn := hbot.connected_of_three_le_natCard hcard
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact not_connected_bot hconn

/-- Every vertex in a 1-tough graph on at least three vertices has at least two neighbors. -/
theorem IsOneTough.two_le_ncard_neighborSet (hcard : 3 ≤ Nat.card V)
    (hG : IsOneTough G) (v : V) : 2 ≤ (G.neighborSet v).ncard := by
  have : Finite V := hG.finite
  have hconn := hG.connected_of_three_le_natCard hcard
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hS : (G.neighborSet v).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact (hconn v w).nonempty_neighborSet_left hw.symm
  by_cases hfull : ((G.neighborSet v)ᶜ \ {v}).Nonempty
  · have hI : G.IsIndepSet ({v} : Set V) := by simp [isIndepSet_iff]
    have hvSc : {v} ⊆ (G.neighborSet v)ᶜ := by
      intro x hx hadj
      rw [Set.mem_singleton_iff.mp hx] at hadj
      exact G.irrefl hadj
    have hanti : G.IsAntiCompleteBetween {v} ((G.neighborSet v)ᶜ \ {v}) := by
      intro x hx y hy hadj
      rw [Set.mem_singleton_iff.mp hx] at hadj
      exact hy.1 hadj
    have h1 := IsIndepSet.ncard_add_one_le_card_connectedComponent_induce hI hvSc hanti hfull
    obtain ⟨u, hu, -⟩ := hfull
    have h2 := hG.card_connectedComponent_induce_compl_le hS ⟨u, hu⟩
    rw [Set.ncard_singleton] at h1
    omega
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hfull
    have hsub : ({v}ᶜ : Set V) ⊆ G.neighborSet v := fun x hx ↦ by
      by_contra hxS
      exact hx (hfull hxS)
    have hle := Set.ncard_le_ncard hsub
    have hsum := Set.ncard_add_ncard_compl ({v} : Set V)
    rw [Set.ncard_singleton] at hsum
    omega

/-- `Fintype`-degree specialization of `PaperLib.SimpleGraph.IsOneTough.two_le_ncard_neighborSet`:
every vertex of a 1-tough graph on `3 ≤ Fintype.card V` vertices has degree at least `2`. -/
theorem IsOneTough.two_le_degree [Fintype V] [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V) (hG : IsOneTough G) (v : V) : 2 ≤ G.degree v := by
  rw [← ncard_neighborSet]
  exact hG.two_le_ncard_neighborSet (by simpa [Nat.card_eq_fintype_card] using hcard) v

end

end AntiCompleteIndependent

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Path Classification -/

section Witnesses

/-- The complete bipartite graph `K_{2, 3}` on `Fin 5` is not 1-tough, witnessed by the two-vertex
cut `S = {0, 1}` whose deletion leaves the `3`-element independent set `{2, 3, 4}`. -/
theorem not_isOneTough_k23Graph : ¬ IsOneTough k23Graph := by
  let S : Set (Fin 5) := {0, 1}
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have hI : k23Graph.IsIndepSet Sᶜ := by
    intro u hu v hv _ hadj
    have hu2 : 2 ≤ u.val := by
      fin_cases u <;> simp_all [S]
    have hv2 : 2 ≤ v.val := by
      fin_cases v <;> simp_all [S]
    rw [k23Graph_adj] at hadj
    omega
  have hSc_card : Sᶜ.ncard = 3 := by
    have hS_card : S.ncard = 2 := Set.ncard_pair h01
    have hsum := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    omega
  have hlt : S.ncard < Sᶜ.ncard := by
    rw [Set.ncard_pair h01, hSc_card]
    omega
  exact IsIndepSet.not_isOneTough_of_compl hI hS Set.Subset.rfl (by simp) hlt

/-- The five-vertex Chvátal witness `chvatalFiveGraph` is 1-tough (since it is Hamiltonian). -/
theorem isOneTough_chvatalFiveGraph : IsOneTough chvatalFiveGraph :=
  IsHamiltonian.isOneTough isHamiltonian_chvatalFiveGraph

/-- A path graph `pathGraph n` (`n : ℕ`) is 1-tough if and only if `n ≤ 2`. -/
theorem isOneTough_pathGraph_iff (n : ℕ) : IsOneTough (pathGraph n) ↔ n ≤ 2 := by
  constructor
  · intro h
    by_contra! hn
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let v2 : Fin n := ⟨2, by omega⟩
    let S : Set (Fin n) := {v1}
    let I : Set (Fin n) := {v0}
    have hI : (pathGraph n).IsIndepSet I := Set.pairwise_singleton _ _
    have hISc : I ⊆ Sᶜ := by
      intro x hx hxS
      have h01 : v0 = v1 := (Set.mem_singleton_iff.mp hx).symm.trans
        (Set.mem_singleton_iff.mp hxS)
      exact absurd (congrArg Fin.val h01) (by dsimp [v0, v1]; omega)
    have hanti : (pathGraph n).IsAntiCompleteBetween I (Sᶜ \ I) := by
      intro x hx y hy hadj
      rw [Set.mem_singleton_iff.mp hx, pathGraph_adj] at hadj
      have hy1 : y.val = 1 := by
        rcases hadj with hdist | hdist <;> dsimp [v0] at hdist <;> omega
      exact hy.1 (Fin.ext hy1)
    have hne : (Sᶜ \ I).Nonempty := by
      refine ⟨v2, ?_, ?_⟩
      · intro h21
        exact absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h21)) (by dsimp [v1, v2]; omega)
      · intro h20
        exact absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h20)) (by dsimp [v0, v2]; omega)
    have hle : S.ncard ≤ I.ncard := by simp [S, I]
    exact IsIndepSet.not_isOneTough_of_compl_ssubset hI ⟨v1, rfl⟩ hISc hanti hne hle h
  · intro hn
    rcases Nat.lt_trichotomy n 2 with hn' | rfl | hn'
    · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
      exact IsOneTough.of_subsingleton _
    · have htop : pathGraph 2 = ⊤ := by
        ext u v
        fin_cases u <;> fin_cases v <;> decide
      rw [htop]
      exact isOneTough_top
    · omega

/-- Concrete `[Nontrivial]` non-1-tough path witness: `pathGraph 3` is not 1-tough. -/
theorem not_isOneTough_pathGraph_three : ¬ IsOneTough (pathGraph 3) := by
  rw [isOneTough_pathGraph_iff]
  omega

end Witnesses

end SimpleGraph

end PaperLib
