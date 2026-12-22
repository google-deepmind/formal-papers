module

public import PaperLib.Combinatorics.Digraph.TournamentPath

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Grünbaum's Exceptional Tournaments and Alternating Path Orientations

This module constructs and characterizes the three exceptional regular tournaments of Grünbaum's
antidirected Hamiltonian path theorem (`T₃` on `Fin 3`, `T₅` on `ZMod 5`, and the Paley
`7`-tournament `T₇` on `ZMod 7`), establishes uniqueness up to isomorphism of non-transitive
`3`-tournaments and balanced `5`-tournaments, develops the structural invariance and symmetry API
of `Digraph.IsGrunbaumException`, and proves that none of the three exceptional tournaments admits
a spanning antidirected path:

1. **Canonical exceptional tournaments (`cycTournamentFinThree`, `regTournamentFive`,
   `paleyTournamentSeven`)**:
   degree regularity, balance, vertex-transitivity, self-converseness, uniqueness of non-transitive
   `3`-tournaments up to isomorphism, and uniqueness of balanced `5`-tournaments up to isomorphism.
2. **Grünbaum exception predicate (`Digraph.IsGrunbaumException`)**:
   invariance under digraph isomorphism and arc reversal, tournament and balance projections, odd
   order and degree formulas `2 * d⁺(v) + 1 = |V|` and `2 * d⁻(v) + 1 = |V|`, exclusion of
   even-order digraphs and sources/sinks, vertex-transitivity, endpoint-prescribed copy transport,
   and existence of directed `3`-cycles.
3. **Alternating direction tuples (`Digraph.altDirs`) and non-embeddability**:
   characterization of antidirected `orientedPath k dirs` as `dirs = altDirs true k` or
   `dirs = altDirs false k`, non-existence of spanning antidirected paths in `T₃`, `T₅`, and `T₇`,
   and the general non-containment theorem `IsGrunbaumException.not_containsCopy_of_isAntiDirected`.
4. **Source/sink extensions of Grünbaum exceptions and the `7`-vertex `T₃`-neighborhood
   dichotomy**:
   alternating-parity invariance `IsTournament.containsCopy_altDirs_iff_altDirs`,
   endpoint-prescribed spanning antidirected paths in `T₃`, `T₅`, and `T₇` adjoined with a source
   or sink (`IsGrunbaumException.exists_copy_altDirs_insert_source`,
   `IsGrunbaumException.exists_copy_altDirs_insert_sink`, and their induced-subset counterparts),
   and the dichotomy `IsTournament.containsCopy_altDirs_or_iso_paleyTournamentSeven` for `7`-vertex
   tournaments of minimum indegree `3` with cyclic `3`-tournament neighborhoods.

## Main declarations

- `Digraph.isBalanced_cycTournamentFinThree`, `Digraph.iso_cycTournamentFinThree_reverse`,
  `Digraph.nonempty_iso_cycTournamentFinThree_iff`
- `Digraph.regTournamentFive`, `Digraph.isTournament_regTournamentFive`,
  `Digraph.isBalanced_regTournamentFive`, `Digraph.isVertexTransitive_regTournamentFive`,
  `Digraph.iso_regTournamentFive_reverse`, `Digraph.iso_regTournamentFive_of_isBalanced`,
  `Digraph.nonempty_iso_regTournamentFive_iff`
- `Digraph.paleyTournamentSeven`, `Digraph.isTournament_paleyTournamentSeven`,
  `Digraph.isBalanced_paleyTournamentSeven`, `Digraph.isVertexTransitive_paleyTournamentSeven`,
  `Digraph.iso_paleyTournamentSeven_reverse`
- `Digraph.IsGrunbaumException`, `Digraph.Iso.isGrunbaumException_iff`,
  `Digraph.isGrunbaumException_reverse_iff`, `Digraph.IsGrunbaumException.isTournament`,
  `Digraph.IsGrunbaumException.isBalanced`, `Digraph.IsGrunbaumException.isVertexTransitive`,
  `Digraph.IsGrunbaumException.exists_copy_apply_eq_of_containsCopy`,
  `Digraph.IsGrunbaumException.exists_cyclic_triangle`
- `Digraph.altDirs`, `Digraph.isAntiDirected_orientedPath_altDirs`,
  `Digraph.isAntiDirected_orientedPath_iff_eq_altDirs`,
  `Digraph.IsGrunbaumException.not_containsCopy_altDirs`,
  `Digraph.IsGrunbaumException.not_containsCopy_of_isAntiDirected`
- `Digraph.IsTournament.containsCopy_altDirs_iff_altDirs`,
  `Digraph.IsGrunbaumException.exists_copy_altDirs_insert_source`,
  `Digraph.IsGrunbaumException.exists_altDirs_true_insert_source`,
  `Digraph.IsGrunbaumException.exists_copy_altDirs_insert_sink`,
  `Digraph.IsGrunbaumException.exists_copy_altDirs_insert_source_induce`,
  `Digraph.IsGrunbaumException.exists_copy_altDirs_insert_sink_end_induce`,
  `Digraph.IsTournament.containsCopy_altDirs_or_iso_paleyTournamentSeven`

## References

* Charbel Bou Hanna, *Paths in tournaments a simple proof of Rosenfeld's Conjecture*,
  arXiv:2011.14394 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace Digraph

/-! ### Section 1: Canonical Exceptional Tournaments (`T₃`, `T₅`, `T₇`) -/

section CanonicalTournaments

private def isoOfEquivOfIsTournament {U V : Type*} {T : Digraph U} {D : Digraph V}
    (hT : T.IsTournament) (hD : D.IsTournament) (e : U ≃ V)
    (hmap : ∀ ⦃i j : U⦄, T.Adj i j → D.Adj (e i) (e j)) : D.Iso T :=
  RelIso.symm
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ ⟨fun hd ↦ by
        have hij : i ≠ j := fun hEq ↦ hD.isLoopless.not_adj_self (e i) (hEq ▸ hd)
        exact (hT.adj_or_adj hij).resolve_right fun hji ↦ hD.isOriented hd (hmap hji),
        fun ht ↦ hmap ht⟩ }

private theorem outDegree_cycTournamentFinThree (v : Fin 3) :
    cycTournamentFinThree.outDegree v = 1 := by
  rw [outDegree_eq_card_filter]; fin_cases v <;> decide

private theorem inDegree_cycTournamentFinThree (v : Fin 3) :
    cycTournamentFinThree.inDegree v = 1 := by
  rw [inDegree_eq_card_filter]; fin_cases v <;> decide

/-- The cyclic `3`-tournament `cycTournamentFinThree` is degree-balanced. -/
theorem isBalanced_cycTournamentFinThree : cycTournamentFinThree.IsBalanced := fun v ↦ by
  rw [inDegree_cycTournamentFinThree, outDegree_cycTournamentFinThree]

/-- `cycTournamentFinThree` is self-converse (`cycTournamentFinThree.reverse` is isomorphic to
`cycTournamentFinThree`). -/
theorem iso_cycTournamentFinThree_reverse :
    Nonempty (cycTournamentFinThree.reverse.Iso cycTournamentFinThree) :=
  ⟨{ toFun := fun x ↦ -x
     invFun := fun x ↦ -x
     left_inv := neg_neg
     right_inv := neg_neg
     map_rel_iff' := fun {u v} ↦ by
       change cycTournamentFinThree.Adj (-u) (-v) ↔ cycTournamentFinThree.Adj v u
       fin_cases u <;> fin_cases v <;> decide }⟩

/-- Every non-transitive tournament on `3` vertices is isomorphic to `cycTournamentFinThree`. -/
theorem IsTournament.iso_cycTournamentFinThree_of_not_isTrans {V : Type*} [Fintype V]
    {D : Digraph V} (hcard : Fintype.card V = 3) (hD : D.IsTournament)
    (hnot : ¬ IsTrans V D.Adj) : Nonempty (D.Iso cycTournamentFinThree) := by
  have hex : ∃ a b c : V, D.Adj a b ∧ D.Adj b c ∧ ¬ D.Adj a c := by
    by_contra hall; push Not at hall; exact hnot ⟨hall⟩
  obtain ⟨a, b, c, hab, hbc, hnac⟩ := hex
  have hab_ne : a ≠ b := hD.isLoopless.ne_of_adj hab
  have hbc_ne : b ≠ c := hD.isLoopless.ne_of_adj hbc
  have hac_ne : a ≠ c := fun hEq ↦ hD.isOriented hab (hEq ▸ hbc)
  have hca : D.Adj c a := (hD.adj_or_adj hac_ne).resolve_left hnac
  let f : Fin 3 → V := ![a, b, c]
  have hinj : Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  refine ⟨isoOfEquivOfIsTournament isTournament_cycTournamentFinThree hD
    (Equiv.ofBijective f hbij) fun {i j} hij ↦ ?_⟩
  change D.Adj (f i) (f j)
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hab, hbc, hca]

/-- A finite digraph is isomorphic to `cycTournamentFinThree` if and only if it is a non-transitive
`3`-vertex tournament. -/
theorem nonempty_iso_cycTournamentFinThree_iff {V : Type*} [Fintype V] {D : Digraph V} :
    Nonempty (D.Iso cycTournamentFinThree) ↔
      Fintype.card V = 3 ∧ D.IsTournament ∧ ¬ IsTrans V D.Adj := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨?_, φ.isTournament_iff.mpr isTournament_cycTournamentFinThree, fun htr ↦ ?_⟩,
    fun ⟨hc, hD, hnt⟩ ↦ hD.iso_cycTournamentFinThree_of_not_isTrans hc hnt⟩
  · simpa using Fintype.card_congr φ.toEquiv
  · refine not_isTrans_cycTournamentFinThree ⟨fun x y z hxy hyz ↦ ?_⟩
    exact φ.symm.map_rel_iff.mp (htr.trans _ _ _ (φ.symm.map_rel_iff.mpr hxy)
      (φ.symm.map_rel_iff.mpr hyz))

/-- The regular circulant `5`-tournament on `ZMod 5` with connection set `{1, 2}`. -/
def regTournamentFive : Digraph (ZMod 5) where
  Adj i j := j - i = 1 ∨ j - i = 2

lemma regTournamentFive_def :
    regTournamentFive = ⟨fun i j ↦ j - i = 1 ∨ j - i = 2⟩ := by rfl

@[simp, grind =] theorem regTournamentFive_adj (i j : ZMod 5) :
    regTournamentFive.Adj i j ↔ j - i = 1 ∨ j - i = 2 := by rfl

/-- Decidable adjacency instance for `Digraph.regTournamentFive`. -/
instance instDecidableRelRegTournamentFiveAdj : DecidableRel regTournamentFive.Adj :=
  fun i j ↦ decidable_of_iff (j - i = 1 ∨ j - i = 2) (regTournamentFive_adj i j).symm

/-- `regTournamentFive` is a tournament on `ZMod 5`. -/
theorem isTournament_regTournamentFive : regTournamentFive.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  exact ⟨by decide, by decide⟩

/-- Every vertex of `regTournamentFive` has outdegree `2`. -/
theorem outDegree_regTournamentFive (i : ZMod 5) : regTournamentFive.outDegree i = 2 := by
  revert i
  have h : ∀ i : ZMod 5, #{w : ZMod 5 | regTournamentFive.Adj i w} = 2 := by decide
  intro i; rw [outDegree_eq_card_filter]; exact h i

/-- Every vertex of `regTournamentFive` has indegree `2`. -/
theorem inDegree_regTournamentFive (i : ZMod 5) : regTournamentFive.inDegree i = 2 := by
  revert i
  have h : ∀ i : ZMod 5, #{u : ZMod 5 | regTournamentFive.Adj u i} = 2 := by decide
  intro i; rw [inDegree_eq_card_filter]; exact h i

/-- `regTournamentFive` is degree-balanced (`2`-regular). -/
theorem isBalanced_regTournamentFive : regTournamentFive.IsBalanced := fun i ↦ by
  rw [inDegree_regTournamentFive, outDegree_regTournamentFive]

/-- `regTournamentFive` is vertex-transitive via additive translations `x ↦ x + c` on `ZMod 5`. -/
theorem isVertexTransitive_regTournamentFive : regTournamentFive.IsVertexTransitive := fun u v ↦
  ⟨{ toFun := fun x ↦ x + (v - u)
     invFun := fun x ↦ x - (v - u)
     left_inv := fun x ↦ add_sub_cancel_right x _
     right_inv := fun x ↦ sub_add_cancel x _
     map_rel_iff' := fun {a b} ↦ by
       simp only [Equiv.coe_fn_mk, regTournamentFive_adj, add_sub_add_right_eq_sub] },
   add_sub_cancel u v⟩

/-- `regTournamentFive` is self-converse via negation `x ↦ -x` on `ZMod 5`. -/
theorem iso_regTournamentFive_reverse :
    Nonempty (regTournamentFive.reverse.Iso regTournamentFive) :=
  ⟨{ toEquiv := Equiv.neg (ZMod 5)
     map_rel_iff' := fun {a b} ↦ by
       simp only [Equiv.neg_apply, regTournamentFive_adj, reverse_adj]
       rw [show -b - -a = a - b by ring] }⟩

private lemma exists_ordered_pair_of_ncard_eq_two {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {S : Set V} (hcard : S.ncard = 2) :
    ∃ x y : V, x ≠ y ∧ D.Adj x y ∧ S = {x, y} := by
  obtain ⟨a, b, hab, hS⟩ := Set.ncard_eq_two.mp hcard
  rcases hD.adj_or_adj hab with hadj | hadj
  · exact ⟨a, b, hab, hadj, hS⟩
  · exact ⟨b, a, hab.symm, hadj, hS.trans (Set.pair_comm a b)⟩

/-- **Uniqueness of the regular `5`-tournament**: every balanced tournament on `5` vertices is
isomorphic to `regTournamentFive`. -/
theorem iso_regTournamentFive_of_isBalanced {V : Type*} [Fintype V] {D : Digraph V}
    (hcard : Fintype.card V = 5) (hD : D.IsTournament) (hbal : D.IsBalanced) :
    Nonempty (D.Iso regTournamentFive) := by
  have hdeg : ∀ v : V, D.outDegree v = 2 ∧ D.inDegree v = 2 := fun v ↦ by
    have hsum := hD.outDegree_add_inDegree v
    have hb := hbal v
    omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  obtain ⟨u₁, u₂, hu₁₂_ne, hu₁₂, hout₀⟩ := exists_ordered_pair_of_ncard_eq_two hD
    ((outDegree_eq_ncard D v₀).symm.trans (hdeg v₀).1)
  obtain ⟨w₁, w₂, hw₁₂_ne, hw₁₂, hin₀⟩ := exists_ordered_pair_of_ncard_eq_two hD
    ((inDegree_eq_ncard D v₀).symm.trans (hdeg v₀).2)
  have hv₀u₁ : D.Adj v₀ u₁ := by
    have h : u₁ ∈ D.outNeighborSet v₀ := hout₀ ▸ Set.mem_insert u₁ {u₂}; exact h
  have hv₀u₂ : D.Adj v₀ u₂ := by
    have h : u₂ ∈ D.outNeighborSet v₀ := hout₀ ▸ Set.mem_insert_of_mem u₁ rfl; exact h
  have hw₁v₀ : D.Adj w₁ v₀ := by
    have h : w₁ ∈ D.inNeighborSet v₀ := hin₀ ▸ Set.mem_insert w₁ {w₂}; exact h
  have hw₂v₀ : D.Adj w₂ v₀ := by
    have h : w₂ ∈ D.inNeighborSet v₀ := hin₀ ▸ Set.mem_insert_of_mem w₁ rfl; exact h
  have hv₀_ne_u₁ : v₀ ≠ u₁ := hD.isLoopless.ne_of_adj hv₀u₁
  have hv₀_ne_u₂ : v₀ ≠ u₂ := hD.isLoopless.ne_of_adj hv₀u₂
  have hw₁_ne_v₀ : w₁ ≠ v₀ := hD.isLoopless.ne_of_adj hw₁v₀
  have hw₂_ne_v₀ : w₂ ≠ v₀ := hD.isLoopless.ne_of_adj hw₂v₀
  have hu_ne_w : ∀ u ∈ ({u₁, u₂} : Set V), ∀ w ∈ ({w₁, w₂} : Set V), u ≠ w := by
    intro u hu w hw hEq
    have h1 : u ∈ D.outNeighborSet v₀ := hout₀ ▸ hu
    have h2 : w ∈ D.inNeighborSet v₀ := hin₀ ▸ hw
    exact hD.isOriented h1 (hEq ▸ h2)
  have hu₁w₁_ne : u₁ ≠ w₁ := hu_ne_w u₁ (by simp) w₁ (by simp)
  have hu₁w₂_ne : u₁ ≠ w₂ := hu_ne_w u₁ (by simp) w₂ (by simp)
  have hu₂w₁_ne : u₂ ≠ w₁ := hu_ne_w u₂ (by simp) w₁ (by simp)
  have hu₂w₂_ne : u₂ ≠ w₂ := hu_ne_w u₂ (by simp) w₂ (by simp)
  have hin_u₂ : D.inNeighborSet u₂ = {v₀, u₁} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · intro x hx; rcases hx with rfl | rfl; exacts [hv₀u₂, hu₁₂]
    · rw [← inDegree_eq_ncard, (hdeg u₂).2, Set.ncard_pair hv₀_ne_u₁]
  have hu₂w₁ : D.Adj u₂ w₁ := (hD.adj_or_adj hu₂w₁_ne).resolve_right fun h ↦ by
    have hm : w₁ ∈ ({v₀, u₁} : Set V) := hin_u₂ ▸ h
    rcases hm with hEq | hEq
    exacts [hw₁_ne_v₀ hEq, hu₁w₁_ne hEq.symm]
  have hu₂w₂ : D.Adj u₂ w₂ := (hD.adj_or_adj hu₂w₂_ne).resolve_right fun h ↦ by
    have hm : w₂ ∈ ({v₀, u₁} : Set V) := hin_u₂ ▸ h
    rcases hm with hEq | hEq
    exacts [hw₂_ne_v₀ hEq, hu₁w₂_ne hEq.symm]
  have hout_w₁ : D.outNeighborSet w₁ = {w₂, v₀} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · intro x hx; rcases hx with rfl | rfl; exacts [hw₁₂, hw₁v₀]
    · rw [← outDegree_eq_ncard, (hdeg w₁).1, Set.ncard_pair hw₂_ne_v₀]
  have hu₁w₁ : D.Adj u₁ w₁ := (hD.adj_or_adj hu₁w₁_ne).resolve_right fun h ↦ by
    have hm : u₁ ∈ ({w₂, v₀} : Set V) := hout_w₁ ▸ h
    rcases hm with hEq | hEq
    exacts [hu₁w₂_ne hEq, hv₀_ne_u₁ hEq.symm]
  have hout_u₁ : D.outNeighborSet u₁ = {u₂, w₁} := by
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · intro x hx; rcases hx with rfl | rfl; exacts [hu₁₂, hu₁w₁]
    · rw [← outDegree_eq_ncard, (hdeg u₁).1, Set.ncard_pair hu₂w₁_ne]
  have hw₂u₁ : D.Adj w₂ u₁ := (hD.adj_or_adj hu₁w₂_ne.symm).resolve_right fun h ↦ by
    have hm : w₂ ∈ ({u₂, w₁} : Set V) := hout_u₁ ▸ h
    rcases hm with hEq | hEq
    exacts [hu₂w₂_ne hEq.symm, hw₁₂_ne hEq.symm]
  let g : ZMod 5 → V := fun i ↦
    if i = 0 then v₀ else if i = 1 then u₁ else if i = 2 then u₂ else if i = 3 then w₁ else w₂
  have hg0 : g 0 = v₀ := by
    dsimp only [g]; split_ifs with h1
    exacts [rfl, (h1 rfl).elim, (h1 rfl).elim, (h1 rfl).elim, (h1 rfl).elim]
  have hg1 : g 1 = u₁ := by
    dsimp only [g]; split_ifs with h1 h2
    exacts [absurd h1 (by decide), rfl, (h2 rfl).elim, (h2 rfl).elim, (h2 rfl).elim]
  have hg2 : g 2 = u₂ := by
    dsimp only [g]; split_ifs with h1 h2 h3
    exacts [absurd h1 (by decide), absurd h2 (by decide), rfl, (h3 rfl).elim, (h3 rfl).elim]
  have hg3 : g 3 = w₁ := by
    dsimp only [g]; split_ifs with h1 h2 h3 h4
    exacts [absurd h1 (by decide), absurd h2 (by decide), absurd h3 (by decide), rfl,
      (h4 rfl).elim]
  have hg4 : g 4 = w₂ := by
    dsimp only [g]; split_ifs with h1 h2 h3 h4
    exacts [absurd h1 (by decide), absurd h2 (by decide), absurd h3 (by decide),
      absurd h4 (by decide), rfl]
  have hz5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have hinj : Injective g := fun i j hij ↦ by
    rcases hz5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases hz5 j with rfl | rfl | rfl | rfl | rfl
    all_goals simp only [hg0, hg1, hg2, hg3, hg4] at hij
    all_goals first | rfl | exact (hv₀_ne_u₁ hij).elim | exact (hv₀_ne_u₁ hij.symm).elim |
      exact (hv₀_ne_u₂ hij).elim | exact (hv₀_ne_u₂ hij.symm).elim |
      exact (hw₁_ne_v₀ hij.symm).elim | exact (hw₁_ne_v₀ hij).elim |
      exact (hw₂_ne_v₀ hij.symm).elim | exact (hw₂_ne_v₀ hij).elim |
      exact (hu₁₂_ne hij).elim | exact (hu₁₂_ne hij.symm).elim |
      exact (hw₁₂_ne hij).elim | exact (hw₁₂_ne hij.symm).elim |
      exact (hu₁w₁_ne hij).elim | exact (hu₁w₁_ne hij.symm).elim |
      exact (hu₁w₂_ne hij).elim | exact (hu₁w₂_ne hij.symm).elim |
      exact (hu₂w₁_ne hij).elim | exact (hu₂w₁_ne hij.symm).elim |
      exact (hu₂w₂_ne hij).elim | exact (hu₂w₂_ne hij.symm).elim
  have hbij : Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩
  have hadj5 : ∀ i j : ZMod 5, regTournamentFive.Adj i j →
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 0) ∨
        (i = 4 ∧ j = 0) ∨ (i = 4 ∧ j = 1) := by decide
  refine ⟨isoOfEquivOfIsTournament isTournament_regTournamentFive hD
    (Equiv.ofBijective g hbij) fun {i j} hij ↦ ?_⟩
  change D.Adj (g i) (g j)
  rcases hadj5 i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp only [hg0, hg1, hg2, hg3, hg4]
  exacts [hv₀u₁, hv₀u₂, hu₁₂, hu₁w₁, hu₂w₁, hu₂w₂, hw₁₂, hw₁v₀, hw₂v₀, hw₂u₁]

/-- A finite digraph is isomorphic to `regTournamentFive` if and only if it is a balanced
tournament on `5` vertices. -/
theorem nonempty_iso_regTournamentFive_iff {V : Type*} [Fintype V] {D : Digraph V} :
    Nonempty (D.Iso regTournamentFive) ↔ Fintype.card V = 5 ∧ D.IsTournament ∧ D.IsBalanced := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨by simpa using Fintype.card_congr φ.toEquiv,
    φ.isTournament_iff.mpr isTournament_regTournamentFive,
    φ.isBalanced_iff.mpr isBalanced_regTournamentFive⟩,
    fun ⟨hc, hD, hb⟩ ↦ iso_regTournamentFive_of_isBalanced hc hD hb⟩

/-- The Paley `7`-tournament on `ZMod 7`, with quadratic-residue connection set `{1, 2, 4}`. -/
def paleyTournamentSeven : Digraph (ZMod 7) where
  Adj i j := j - i = 1 ∨ j - i = 2 ∨ j - i = 4

lemma paleyTournamentSeven_def :
    paleyTournamentSeven = ⟨fun i j ↦ j - i = 1 ∨ j - i = 2 ∨ j - i = 4⟩ := by rfl

@[simp, grind =] theorem paleyTournamentSeven_adj (i j : ZMod 7) :
    paleyTournamentSeven.Adj i j ↔ j - i = 1 ∨ j - i = 2 ∨ j - i = 4 := by rfl

/-- Decidable adjacency instance for `Digraph.paleyTournamentSeven`. -/
instance instDecidableRelPaleyTournamentSevenAdj : DecidableRel paleyTournamentSeven.Adj :=
  fun i j ↦ decidable_of_iff (j - i = 1 ∨ j - i = 2 ∨ j - i = 4) (paleyTournamentSeven_adj i j).symm

/-- `paleyTournamentSeven` is a tournament on `ZMod 7`. -/
theorem isTournament_paleyTournamentSeven : paleyTournamentSeven.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  exact ⟨by decide, by decide⟩

/-- Every vertex of `paleyTournamentSeven` has outdegree `3`. -/
theorem outDegree_paleyTournamentSeven (i : ZMod 7) : paleyTournamentSeven.outDegree i = 3 := by
  have h : ∀ j : ZMod 7, #{w : ZMod 7 | paleyTournamentSeven.Adj j w} = 3 := by decide
  rw [outDegree_eq_card_filter]; exact h i

/-- Every vertex of `paleyTournamentSeven` has indegree `3`. -/
theorem inDegree_paleyTournamentSeven (i : ZMod 7) : paleyTournamentSeven.inDegree i = 3 := by
  have h : ∀ j : ZMod 7, #{u : ZMod 7 | paleyTournamentSeven.Adj u j} = 3 := by decide
  rw [inDegree_eq_card_filter]; exact h i

/-- `paleyTournamentSeven` is degree-balanced (`3`-regular). -/
theorem isBalanced_paleyTournamentSeven : paleyTournamentSeven.IsBalanced := fun i ↦ by
  rw [inDegree_paleyTournamentSeven, outDegree_paleyTournamentSeven]

/-- `paleyTournamentSeven` is vertex-transitive via additive translations `x ↦ x + c` on `ZMod 7`.
-/
theorem isVertexTransitive_paleyTournamentSeven : paleyTournamentSeven.IsVertexTransitive :=
  fun u v ↦
    ⟨{ toFun := fun x ↦ x + (v - u)
       invFun := fun x ↦ x - (v - u)
       left_inv := fun x ↦ add_sub_cancel_right x _
       right_inv := fun x ↦ sub_add_cancel x _
       map_rel_iff' := fun {a b} ↦ by
         simp only [Equiv.coe_fn_mk, paleyTournamentSeven_adj, add_sub_add_right_eq_sub] },
     add_sub_cancel u v⟩

/-- `paleyTournamentSeven` is self-converse via negation `x ↦ -x` on `ZMod 7`. -/
theorem iso_paleyTournamentSeven_reverse :
    Nonempty (paleyTournamentSeven.reverse.Iso paleyTournamentSeven) :=
  ⟨{ toEquiv := Equiv.neg (ZMod 7)
     map_rel_iff' := fun {a b} ↦ by
       simp only [Equiv.neg_apply, paleyTournamentSeven_adj, reverse_adj]
       rw [show -b - -a = a - b by ring] }⟩

end CanonicalTournaments

/-! ### Section 2: `IsGrunbaumException` and Structural Invariance -/

section GrunbaumExceptionPredicate

/-- A finite digraph `D` on `V` is a **Grünbaum exception** if it is isomorphic to the cyclic
`3`-tournament `cycTournamentFinThree`, is a balanced `5`-tournament (equivalently isomorphic to
`regTournamentFive`), or is isomorphic to the Paley `7`-tournament `paleyTournamentSeven`. -/
def IsGrunbaumException {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  (Fintype.card V = 3 ∧ Nonempty (D.Iso cycTournamentFinThree)) ∨
    (Fintype.card V = 5 ∧ D.IsTournament ∧ D.IsBalanced) ∨
    (Fintype.card V = 7 ∧ Nonempty (D.Iso paleyTournamentSeven))

lemma isGrunbaumException_def {V : Type*} [Fintype V] (D : Digraph V) :
    D.IsGrunbaumException =
      ((Fintype.card V = 3 ∧ Nonempty (D.Iso cycTournamentFinThree)) ∨
        (Fintype.card V = 5 ∧ D.IsTournament ∧ D.IsBalanced) ∨
        (Fintype.card V = 7 ∧ Nonempty (D.Iso paleyTournamentSeven))) := by rfl

@[simp, grind =] theorem isGrunbaumException_iff {V : Type*} [Fintype V] {D : Digraph V} :
    D.IsGrunbaumException ↔
      (Fintype.card V = 3 ∧ Nonempty (D.Iso cycTournamentFinThree)) ∨
        (Fintype.card V = 5 ∧ D.IsTournament ∧ D.IsBalanced) ∨
        (Fintype.card V = 7 ∧ Nonempty (D.Iso paleyTournamentSeven)) := by rfl

/-- `cycTournamentFinThree` is a Grünbaum exception. -/
theorem isGrunbaumException_cycTournamentFinThree : cycTournamentFinThree.IsGrunbaumException :=
  .inl ⟨Fintype.card_fin 3, ⟨RelIso.refl _⟩⟩

/-- `regTournamentFive` is a Grünbaum exception. -/
theorem isGrunbaumException_regTournamentFive : regTournamentFive.IsGrunbaumException :=
  .inr (.inl ⟨ZMod.card 5, isTournament_regTournamentFive, isBalanced_regTournamentFive⟩)

/-- `paleyTournamentSeven` is a Grünbaum exception. -/
theorem isGrunbaumException_paleyTournamentSeven : paleyTournamentSeven.IsGrunbaumException :=
  .inr (.inr ⟨ZMod.card 7, ⟨RelIso.refl _⟩⟩)

/-- Digraph isomorphisms preserve and reflect `IsGrunbaumException`. -/
theorem Iso.isGrunbaumException_iff {V W : Type*} [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) : D.IsGrunbaumException ↔ E.IsGrunbaumException := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hc, ⟨ψ⟩⟩ | ⟨hc, hT, hb⟩ | ⟨hc, ⟨ψ⟩⟩
    · exact .inl ⟨hcard ▸ hc, ⟨φ.symm.trans ψ⟩⟩
    · exact .inr (.inl ⟨hcard ▸ hc, φ.isTournament_iff.mp hT, φ.isBalanced_iff.mp hb⟩)
    · exact .inr (.inr ⟨hcard ▸ hc, ⟨φ.symm.trans ψ⟩⟩)
  · rcases h with ⟨hc, ⟨ψ⟩⟩ | ⟨hc, hT, hb⟩ | ⟨hc, ⟨ψ⟩⟩
    · exact .inl ⟨hcard.trans hc, ⟨φ.trans ψ⟩⟩
    · exact .inr (.inl ⟨hcard.trans hc, φ.isTournament_iff.mpr hT, φ.isBalanced_iff.mpr hb⟩)
    · exact .inr (.inr ⟨hcard.trans hc, ⟨φ.trans ψ⟩⟩)

/-- Arc reversal preserves and reflects `IsGrunbaumException`. -/
theorem isGrunbaumException_reverse_iff {V : Type*} [Fintype V] {D : Digraph V} :
    D.reverse.IsGrunbaumException ↔ D.IsGrunbaumException := by
  suffices h : ∀ {E : Digraph V}, E.IsGrunbaumException → E.reverse.IsGrunbaumException from
    ⟨fun hr ↦ reverse_reverse D ▸ h hr, h⟩
  intro E hE
  rcases hE with ⟨hc, ⟨ψ⟩⟩ | ⟨hc, hT, hb⟩ | ⟨hc, ⟨ψ⟩⟩
  · obtain ⟨ρ⟩ := iso_cycTournamentFinThree_reverse
    exact .inl ⟨hc, ⟨ψ.reverse.trans ρ⟩⟩
  · exact .inr (.inl ⟨hc, isTournament_reverse_iff.mpr hT, hb.reverse⟩)
  · obtain ⟨ρ⟩ := iso_paleyTournamentSeven_reverse
    exact .inr (.inr ⟨hc, ⟨ψ.reverse.trans ρ⟩⟩)

/-- Every Grünbaum exception is a tournament. -/
theorem IsGrunbaumException.isTournament {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsGrunbaumException) : D.IsTournament := by
  rcases h with ⟨_, ⟨ψ⟩⟩ | ⟨_, hT, _⟩ | ⟨_, ⟨ψ⟩⟩
  · exact ψ.isTournament_iff.mpr isTournament_cycTournamentFinThree
  · exact hT
  · exact ψ.isTournament_iff.mpr isTournament_paleyTournamentSeven

/-- Every Grünbaum exception is degree-balanced. -/
theorem IsGrunbaumException.isBalanced {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsGrunbaumException) : D.IsBalanced := by
  rcases h with ⟨_, ⟨ψ⟩⟩ | ⟨_, _, hb⟩ | ⟨_, ⟨ψ⟩⟩
  · exact ψ.isBalanced_iff.mpr isBalanced_cycTournamentFinThree
  · exact hb
  · exact ψ.isBalanced_iff.mpr isBalanced_paleyTournamentSeven

/-- Every Grünbaum exception has `3`, `5`, or `7` vertices. -/
theorem IsGrunbaumException.card_eq {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsGrunbaumException) :
    Fintype.card V = 3 ∨ Fintype.card V = 5 ∨ Fintype.card V = 7 := by
  rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  exacts [.inl hc, .inr (.inl hc), .inr (.inr hc)]

/-- Every Grünbaum exception has odd vertex count. -/
theorem IsGrunbaumException.odd_card {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsGrunbaumException) : Odd (Fintype.card V) := by
  rcases h.card_eq with hc | hc | hc <;> rw [hc] <;> decide

/-- No digraph on an even number of vertices is a Grünbaum exception. -/
theorem not_isGrunbaumException_of_even_card {V : Type*} [Fintype V] {D : Digraph V}
    (heven : Even (Fintype.card V)) : ¬ D.IsGrunbaumException := fun h ↦
  Nat.not_odd_iff_even.mpr heven h.odd_card

/-- In a Grünbaum exception `D`, every vertex `v` satisfies `2 * D.outDegree v + 1 = |V|`. -/
theorem IsGrunbaumException.two_mul_outDegree_add_one {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsGrunbaumException) (v : V) : 2 * D.outDegree v + 1 = Fintype.card V := by
  have hsum := h.isTournament.outDegree_add_inDegree v
  have hbal := h.isBalanced v
  rcases h.card_eq with hc | hc | hc <;> omega

/-- In a Grünbaum exception `D`, every vertex `v` satisfies `2 * D.inDegree v + 1 = |V|`. -/
theorem IsGrunbaumException.two_mul_inDegree_add_one {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsGrunbaumException) (v : V) : 2 * D.inDegree v + 1 = Fintype.card V := by
  rw [h.isBalanced v, h.two_mul_outDegree_add_one v]

/-- No digraph possessing a sink (`D.outDegree v = 0`) is a Grünbaum exception. -/
theorem not_isGrunbaumException_of_outDegree_eq_zero {V : Type*} [Fintype V] {D : Digraph V}
    {v : V} (hv : D.outDegree v = 0) : ¬ D.IsGrunbaumException := fun h ↦ by
  have hdeg := h.two_mul_outDegree_add_one v
  rcases h.card_eq with hc | hc | hc <;> omega

/-- No digraph possessing a source (`D.inDegree v = 0`) is a Grünbaum exception. -/
theorem not_isGrunbaumException_of_inDegree_eq_zero {V : Type*} [Fintype V] {D : Digraph V}
    {v : V} (hv : D.inDegree v = 0) : ¬ D.IsGrunbaumException := fun h ↦ by
  have hdeg := h.two_mul_inDegree_add_one v
  rcases h.card_eq with hc | hc | hc <;> omega

/-- Every Grünbaum exception is vertex-transitive. -/
theorem IsGrunbaumException.isVertexTransitive {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsGrunbaumException) : D.IsVertexTransitive := by
  rcases h with ⟨_, ⟨ψ⟩⟩ | ⟨hc, hT, hb⟩ | ⟨_, ⟨ψ⟩⟩
  · exact ψ.isVertexTransitive_iff.mpr isVertexTransitive_cycTournamentFinThree
  · obtain ⟨ψ⟩ := iso_regTournamentFive_of_isBalanced hc hT hb
    exact ψ.isVertexTransitive_iff.mpr isVertexTransitive_regTournamentFive
  · exact ψ.isVertexTransitive_iff.mpr isVertexTransitive_paleyTournamentSeven

/-- In a vertex-transitive host digraph `D`, any copy of `P` in `D` can be transported by an
automorphism of `D` to map a prescribed vertex `u₀ : U` to any prescribed target `x : V`. -/
theorem IsVertexTransitive.exists_copy_apply_eq_of_containsCopy {U V : Type*} {P : Digraph U}
    {D : Digraph V} (hvt : D.IsVertexTransitive) (hc : P.ContainsCopy D) (u₀ : U) (x : V) :
    ∃ f : P.Copy D, f u₀ = x := by
  obtain ⟨g⟩ := hc
  obtain ⟨φ, hφ⟩ := hvt (g u₀) x
  exact ⟨(Copy.ofIso φ).comp g, hφ⟩

/-- In a Grünbaum exception `D`, any copy of `P` in `D` can be transported to send `u₀` to any
prescribed vertex `x : V`. -/
theorem IsGrunbaumException.exists_copy_apply_eq_of_containsCopy {U V : Type*} [Fintype V]
    {P : Digraph U} {D : Digraph V} (h : D.IsGrunbaumException) (hc : P.ContainsCopy D) (u₀ : U)
    (x : V) : ∃ f : P.Copy D, f u₀ = x :=
  h.isVertexTransitive.exists_copy_apply_eq_of_containsCopy hc u₀ x

/-- Every Grünbaum exception contains a directed `3`-cycle `a → b → c → a`. -/
theorem IsGrunbaumException.exists_cyclic_triangle {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsGrunbaumException) : ∃ a b c : V, D.Adj a b ∧ D.Adj b c ∧ D.Adj c a := by
  rcases h with ⟨_, ⟨ψ⟩⟩ | ⟨hc, hT, hb⟩ | ⟨_, ⟨ψ⟩⟩
  · exact ⟨ψ.symm 0, ψ.symm 1, ψ.symm 2, ψ.symm.map_rel_iff.mpr (by decide),
      ψ.symm.map_rel_iff.mpr (by decide), ψ.symm.map_rel_iff.mpr (by decide)⟩
  · obtain ⟨ψ⟩ := iso_regTournamentFive_of_isBalanced hc hT hb
    exact ⟨ψ.symm 0, ψ.symm 1, ψ.symm 3, ψ.symm.map_rel_iff.mpr (by decide),
      ψ.symm.map_rel_iff.mpr (by decide), ψ.symm.map_rel_iff.mpr (by decide)⟩
  · exact ⟨ψ.symm 0, ψ.symm 1, ψ.symm 3, ψ.symm.map_rel_iff.mpr (by decide),
      ψ.symm.map_rel_iff.mpr (by decide), ψ.symm.map_rel_iff.mpr (by decide)⟩

end GrunbaumExceptionPredicate

/-! ### Section 3: Alternating Direction Tuples and Non-Embeddability in `T₃`, `T₅`, `T₇` -/

section AlternatingPathsAndNonEmbeddability

/-- The alternating edge-direction tuple of length `k` starting with `b : Bool` at index `0`:
`altDirs b k i = b` for even `i`, and `!b` for odd `i`. -/
def altDirs (b : Bool) (k : ℕ) : Fin k → Bool :=
  fun i ↦ if i.val % 2 = 0 then b else !b

lemma altDirs_def (b : Bool) (k : ℕ) :
    altDirs b k = fun i ↦ if i.val % 2 = 0 then b else !b := by rfl

@[simp, grind =] theorem altDirs_apply (b : Bool) (k : ℕ) (i : Fin k) :
    altDirs b k i = if i.val % 2 = 0 then b else !b := by rfl

theorem not_comp_altDirs (b : Bool) (k : ℕ) :
    (fun i ↦ !altDirs b k i) = altDirs (!b) k := by
  funext i; simp only [altDirs_apply]; split_ifs <;> simp

theorem orientedPath_altDirs_reverse (b : Bool) (k : ℕ) :
    (orientedPath k (altDirs b k)).reverse = orientedPath k (altDirs (!b) k) := by
  rw [orientedPath_reverse, not_comp_altDirs]

/-- Reversing the vertex order of `altDirs b k` yields `altDirs (if k % 2 = 0 then b else !b) k`. -/
theorem not_altDirs_rev (b : Bool) (k : ℕ) :
    (fun i : Fin k ↦ !(altDirs b k i.rev)) = altDirs (if k % 2 = 0 then b else !b) k := by
  funext i
  simp only [altDirs_apply, Fin.val_rev]
  have hi : i.val < k := i.isLt
  by_cases hk : k % 2 = 0 <;> by_cases hpar : i.val % 2 = 0
  · have hodd : (k - (i.val + 1)) % 2 ≠ 0 := by omega
    simp [hk, hpar, hodd]
  · have hev : (k - (i.val + 1)) % 2 = 0 := by omega
    simp [hk, hpar, hev]
  · have hev : (k - (i.val + 1)) % 2 = 0 := by omega
    simp [hk, hpar, hev]
  · have hodd : (k - (i.val + 1)) % 2 ≠ 0 := by omega
    simp [hk, hpar, hodd]

/-- Every canonical oriented path `orientedPath k (altDirs b k)` is antidirected. -/
theorem isAntiDirected_orientedPath_altDirs (b : Bool) (k : ℕ) :
    (orientedPath k (altDirs b k)).IsAntiDirected := by
  rw [isAntiDirected_orientedPath_iff]
  intro i hi
  simp only [altDirs_apply]
  by_cases hpar : i % 2 = 0
  · have hnext : (i + 1) % 2 ≠ 0 := by omega
    simp [hpar, hnext]
  · have hnext : (i + 1) % 2 = 0 := by omega
    simp [hpar, hnext]

/-- A canonical oriented path `orientedPath k dirs` is antidirected if and only if `dirs` equals
`altDirs true k` or `altDirs false k`. -/
theorem isAntiDirected_orientedPath_iff_eq_altDirs {k : ℕ} {dirs : Fin k → Bool} :
    (orientedPath k dirs).IsAntiDirected ↔ dirs = altDirs true k ∨ dirs = altDirs false k := by
  refine ⟨fun had ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ isAntiDirected_orientedPath_altDirs true k)
    (fun e ↦ e ▸ isAntiDirected_orientedPath_altDirs false k)⟩
  rcases k with _ | k
  · exact .inl (funext fun i ↦ i.elim0)
  · rw [isAntiDirected_orientedPath_iff] at had
    have heq : dirs = altDirs (dirs 0) (k + 1) := by
      funext ⟨m, hm⟩
      induction m with
      | zero => simp [altDirs_apply]
      | succ m ih =>
        have hstep := had m hm
        rw [ih (Nat.lt_of_succ_lt hm)] at hstep
        simp only [altDirs_apply] at hstep ⊢
        by_cases hpar : m % 2 = 0
        · have hnext : (m + 1) % 2 ≠ 0 := by omega
          simp only [hpar, ↓reduceIte] at hstep
          simp only [hnext, ↓reduceIte]
          revert hstep; cases dirs ⟨m + 1, hm⟩ <;> cases dirs 0 <;> decide
        · have hnext : (m + 1) % 2 = 0 := by omega
          simp only [hpar, ↓reduceIte] at hstep
          simp only [hnext, ↓reduceIte]
          revert hstep; cases dirs ⟨m + 1, hm⟩ <;> cases dirs 0 <;> decide
    cases hb : dirs 0
    · exact .inr (heq.trans (hb ▸ rfl))
    · exact .inl (heq.trans (hb ▸ rfl))

/-- `cycTournamentFinThree` does not contain a copy of the `3`-vertex antidirected path
`orientedPath 2 (altDirs true 2)`. -/
theorem not_containsCopy_altDirs_cycTournamentFinThree :
    ¬ (orientedPath 2 (altDirs true 2)).ContainsCopy cycTournamentFinThree := by
  rintro ⟨f⟩
  have hle := f.inDegree_le 1
  have hinP : (orientedPath 2 (altDirs true 2)).inDegree 1 = 2 := by
    rw [inDegree_eq_card_filter]; decide
  rw [hinP, inDegree_cycTournamentFinThree] at hle
  omega

/-- `regTournamentFive` does not contain a copy of the `5`-vertex antidirected path
`orientedPath 4 (altDirs true 4)`. -/
theorem not_containsCopy_altDirs_regTournamentFive :
    ¬ (orientedPath 4 (altDirs true 4)).ContainsCopy regTournamentFive := by
  intro hc
  obtain ⟨f, hf0⟩ :=
    isVertexTransitive_regTournamentFive.exists_copy_apply_eq_of_containsCopy hc 0 0
  have e0 : regTournamentFive.Adj 0 (f 1) := hf0 ▸ f.map_adj (by decide)
  have e1 : regTournamentFive.Adj (f 2) (f 1) := f.map_adj (by decide)
  have e2 : regTournamentFive.Adj (f 2) (f 3) := f.map_adj (by decide)
  have e3 : regTournamentFive.Adj (f 4) (f 3) := f.map_adj (by decide)
  have n02 : (0 : ZMod 5) ≠ f 2 := hf0 ▸ f.injective.ne (by decide)
  have n03 : (0 : ZMod 5) ≠ f 3 := hf0 ▸ f.injective.ne (by decide)
  have n04 : (0 : ZMod 5) ≠ f 4 := hf0 ▸ f.injective.ne (by decide)
  have n13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have n14 : f 1 ≠ f 4 := f.injective.ne (by decide)
  have n24 : f 2 ≠ f 4 := f.injective.ne (by decide)
  rcases (by decide : ∀ x : ZMod 5, regTournamentFive.Adj 0 x → x = 1 ∨ x = 2) (f 1) e0 with
    h1 | h1
  · rw [h1] at e1 n13
    have h2 : f 2 = 4 :=
      (by decide : ∀ x : ZMod 5, 0 ≠ x → regTournamentFive.Adj x 1 → x = 4) (f 2) n02 e1
    rw [h2] at e2
    exact (by decide : ∀ x : ZMod 5, 0 ≠ x → 1 ≠ x → ¬ regTournamentFive.Adj 4 x) (f 3) n03 n13 e2
  · rw [h1] at e1 n13 n14
    have h2 : f 2 = 1 :=
      (by decide : ∀ x : ZMod 5, 0 ≠ x → regTournamentFive.Adj x 2 → x = 1) (f 2) n02 e1
    rw [h2] at e2 n24
    have h3 : f 3 = 3 :=
      (by decide : ∀ x : ZMod 5, 0 ≠ x → 2 ≠ x → regTournamentFive.Adj 1 x → x = 3)
        (f 3) n03 n13 e2
    rw [h3] at e3
    exact (by decide : ∀ x : ZMod 5, 0 ≠ x → 2 ≠ x → 1 ≠ x → ¬ regTournamentFive.Adj x 3)
      (f 4) n04 n14 n24 e3

private def paleyMulTwoIso : paleyTournamentSeven.Iso paleyTournamentSeven where
  toFun x := 2 * x
  invFun x := 4 * x
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := fun {x y} ↦ by
    change (2 * y - 2 * x = 1 ∨ 2 * y - 2 * x = 2 ∨ 2 * y - 2 * x = 4) ↔
      (y - x = 1 ∨ y - x = 2 ∨ y - x = 4)
    rw [show 2 * y - 2 * x = 2 * (y - x) by ring]
    exact (by decide : ∀ d : ZMod 7,
      (2 * d = 1 ∨ 2 * d = 2 ∨ 2 * d = 4) ↔ (d = 1 ∨ d = 2 ∨ d = 4)) (y - x)

/-- `paleyTournamentSeven` does not contain a copy of the `7`-vertex antidirected path
`orientedPath 6 (altDirs true 6)`. -/
theorem not_containsCopy_altDirs_paleyTournamentSeven :
    ¬ (orientedPath 6 (altDirs true 6)).ContainsCopy paleyTournamentSeven := by
  intro hc
  obtain ⟨g, hg0⟩ :=
    isVertexTransitive_paleyTournamentSeven.exists_copy_apply_eq_of_containsCopy hc 0 0
  have hg01 : paleyTournamentSeven.Adj 0 (g 1) := hg0 ▸ g.map_adj (by decide)
  have hg1_cases : g 1 = 1 ∨ g 1 = 2 ∨ g 1 = 4 :=
    (by decide : ∀ y : ZMod 7, paleyTournamentSeven.Adj 0 y → y = 1 ∨ y = 2 ∨ y = 4) (g 1) hg01
  have hex01 : ∃ f : (orientedPath 6 (altDirs true 6)).Copy paleyTournamentSeven,
      f 0 = 0 ∧ f 1 = 1 := by
    rcases hg1_cases with h1 | h2 | h4
    · exact ⟨g, hg0, h1⟩
    · exact ⟨(Copy.ofIso (paleyMulTwoIso.trans paleyMulTwoIso)).comp g,
        by change 2 * (2 * g 0) = 0; rw [hg0]; decide,
        by change 2 * (2 * g 1) = 1; rw [h2]; decide⟩
    · exact ⟨(Copy.ofIso paleyMulTwoIso).comp g,
        by change 2 * g 0 = 0; rw [hg0]; decide,
        by change 2 * g 1 = 1; rw [h4]; decide⟩
  obtain ⟨f, hf0, hf1⟩ := hex01
  have e1 : paleyTournamentSeven.Adj (f 2) 1 := hf1 ▸ f.map_adj (by decide)
  have e2 : paleyTournamentSeven.Adj (f 2) (f 3) := f.map_adj (by decide)
  have e3 : paleyTournamentSeven.Adj (f 4) (f 3) := f.map_adj (by decide)
  have e4 : paleyTournamentSeven.Adj (f 4) (f 5) := f.map_adj (by decide)
  have e5 : paleyTournamentSeven.Adj (f 6) (f 5) := f.map_adj (by decide)
  have n02 : (0 : ZMod 7) ≠ f 2 := hf0 ▸ f.injective.ne (by decide)
  have n03 : (0 : ZMod 7) ≠ f 3 := hf0 ▸ f.injective.ne (by decide)
  have n05 : (0 : ZMod 7) ≠ f 5 := hf0 ▸ f.injective.ne (by decide)
  have n06 : (0 : ZMod 7) ≠ f 6 := hf0 ▸ f.injective.ne (by decide)
  have n13 : (1 : ZMod 7) ≠ f 3 := hf1 ▸ f.injective.ne (by decide)
  have n14 : (1 : ZMod 7) ≠ f 4 := hf1 ▸ f.injective.ne (by decide)
  have n16 : (1 : ZMod 7) ≠ f 6 := hf1 ▸ f.injective.ne (by decide)
  have n24 : f 2 ≠ f 4 := f.injective.ne (by decide)
  have n25 : f 2 ≠ f 5 := f.injective.ne (by decide)
  have n35 : f 3 ≠ f 5 := f.injective.ne (by decide)
  have n36 : f 3 ≠ f 6 := f.injective.ne (by decide)
  have n46 : f 4 ≠ f 6 := f.injective.ne (by decide)
  rcases (by decide : ∀ x : ZMod 7, 0 ≠ x → paleyTournamentSeven.Adj x 1 → x = 4 ∨ x = 6)
      (f 2) n02 e1 with h2 | h2
  · rw [h2] at e2 n24 n25
    rcases (by decide : ∀ x : ZMod 7, 1 ≠ x → paleyTournamentSeven.Adj 4 x → x = 5 ∨ x = 6)
        (f 3) n13 e2 with h3 | h3
    · rw [h3] at e3 n35
      have h4 : f 4 = 3 :=
        (by decide : ∀ x : ZMod 7, 1 ≠ x → 4 ≠ x → paleyTournamentSeven.Adj x 5 → x = 3)
          (f 4) n14 n24 e3
      rw [h4] at e4
      exact (by decide : ∀ x : ZMod 7, 0 ≠ x → 4 ≠ x → 5 ≠ x → ¬ paleyTournamentSeven.Adj 3 x)
        (f 5) n05 n25 n35 e4
    · rw [h3] at e3 n35 n36
      rcases (by decide : ∀ x : ZMod 7, 4 ≠ x → paleyTournamentSeven.Adj x 6 → x = 2 ∨ x = 5)
          (f 4) n24 e3 with h4 | h4
      · rw [h4] at e4 n46
        have h5 : f 5 = 3 :=
          (by decide : ∀ x : ZMod 7, 4 ≠ x → 6 ≠ x → paleyTournamentSeven.Adj 2 x → x = 3)
            (f 5) n25 n35 e4
        rw [h5] at e5
        exact (by decide : ∀ x : ZMod 7, 1 ≠ x → 6 ≠ x → 2 ≠ x → ¬ paleyTournamentSeven.Adj x 3)
          (f 6) n16 n36 n46 e5
      · rw [h4] at e4 n46
        have h5 : f 5 = 2 :=
          (by decide : ∀ x : ZMod 7, 0 ≠ x → 6 ≠ x → paleyTournamentSeven.Adj 5 x → x = 2)
            (f 5) n05 n35 e4
        rw [h5] at e5
        exact (by decide : ∀ x : ZMod 7, 0 ≠ x → 1 ≠ x → 5 ≠ x → ¬ paleyTournamentSeven.Adj x 2)
          (f 6) n06 n16 n46 e5
  · rw [h2] at e2 n24 n25
    have h3 : f 3 = 3 :=
      (by decide : ∀ x : ZMod 7, 0 ≠ x → 1 ≠ x → paleyTournamentSeven.Adj 6 x → x = 3)
        (f 3) n03 n13 e2
    rw [h3] at e3 n35 n36
    have h4 : f 4 = 2 :=
      (by decide : ∀ x : ZMod 7, 1 ≠ x → 6 ≠ x → paleyTournamentSeven.Adj x 3 → x = 2)
        (f 4) n14 n24 e3
    rw [h4] at e4 n46
    have h5 : f 5 = 4 :=
      (by decide : ∀ x : ZMod 7, 6 ≠ x → 3 ≠ x → paleyTournamentSeven.Adj 2 x → x = 4)
        (f 5) n25 n35 e4
    rw [h5] at e5
    exact (by decide : ∀ x : ZMod 7, 0 ≠ x → 3 ≠ x → 2 ≠ x → ¬ paleyTournamentSeven.Adj x 4)
      (f 6) n06 n36 n46 e5

/-- No Grünbaum exception `D` contains a spanning canonical antidirected path
`orientedPath k (altDirs b k)` (`k + 1 = Fintype.card V`). -/
theorem IsGrunbaumException.not_containsCopy_altDirs {V : Type*} [Fintype V] {D : Digraph V}
    (h : D.IsGrunbaumException) {k : ℕ} (hk : k + 1 = Fintype.card V) (b : Bool) :
    ¬ (orientedPath k (altDirs b k)).ContainsCopy D := by
  suffices htrue : ¬ (orientedPath k (altDirs true k)).ContainsCopy D by
    cases b
    · intro hfalse
      have hrev : (orientedPath k (altDirs true k)).ContainsCopy D.reverse := by
        rw [← containsCopy_reverse_iff, orientedPath_altDirs_reverse, Bool.not_true,
          reverse_reverse]
        exact hfalse
      exact htrue ((h.isTournament.containsCopy_orientedPath_reverse_iff (altDirs true k)).mp hrev)
    · exact htrue
  rcases h with ⟨hc, ⟨ψ⟩⟩ | ⟨hc, hT, hb⟩ | ⟨hc, ⟨ψ⟩⟩
  · have hk2 : k = 2 := by omega
    subst hk2
    exact fun hcopy ↦ not_containsCopy_altDirs_cycTournamentFinThree
      (ψ.containsCopy_iff_right.mp hcopy)
  · have hk4 : k = 4 := by omega
    subst hk4
    obtain ⟨ψ⟩ := iso_regTournamentFive_of_isBalanced hc hT hb
    exact fun hcopy ↦ not_containsCopy_altDirs_regTournamentFive
      (ψ.containsCopy_iff_right.mp hcopy)
  · have hk6 : k = 6 := by omega
    subst hk6
    exact fun hcopy ↦ not_containsCopy_altDirs_paleyTournamentSeven
      (ψ.containsCopy_iff_right.mp hcopy)

/-- No Grünbaum exception `D` contains a spanning antidirected `orientedPath k dirs`. -/
theorem IsGrunbaumException.not_containsCopy_orientedPath_of_isAntiDirected {V : Type*}
    [Fintype V] {D : Digraph V} (h : D.IsGrunbaumException) {k : ℕ} {dirs : Fin k → Bool}
    (had : (orientedPath k dirs).IsAntiDirected) (hk : k + 1 = Fintype.card V) :
    ¬ (orientedPath k dirs).ContainsCopy D := by
  rcases isAntiDirected_orientedPath_iff_eq_altDirs.mp had with rfl | rfl
  exacts [h.not_containsCopy_altDirs hk true, h.not_containsCopy_altDirs hk false]

/-- No Grünbaum exception `D` contains a spanning antidirected oriented path `P`. -/
theorem IsGrunbaumException.not_containsCopy_of_isAntiDirected {U V : Type*} [Fintype U]
    [Fintype V] {P : Digraph U} {D : Digraph V} (h : D.IsGrunbaumException)
    (hP : P.IsOrientedPath) (had : P.IsAntiDirected) (hcard : Fintype.card U = Fintype.card V) :
    ¬ P.ContainsCopy D := by
  have hpos : 1 ≤ Fintype.card U := by
    rcases h.card_eq with hc | hc | hc <;> omega
  obtain ⟨dirs, ⟨φ⟩⟩ := hP.exists_iso_orientedPath hpos
  have had' : (orientedPath (Fintype.card U - 1) dirs).IsAntiDirected := by
    rw [isAntiDirected_iff]
    intro a b c ⟨hab, hbc⟩
    exact had (φ.symm a) (φ.symm b) (φ.symm c)
      ⟨φ.symm.map_rel_iff.mpr hab, φ.symm.map_rel_iff.mpr hbc⟩
  rw [φ.containsCopy_iff_left]
  exact h.not_containsCopy_orientedPath_of_isAntiDirected had' (by omega)

end AlternatingPathsAndNonEmbeddability

/-! ### Section 4: Source/Sink Extensions and the `7`-Vertex `T₃`-Neighborhood Dichotomy -/

section ExtensionsAndDichotomy

/-- In any finite tournament `D`, containment of `orientedPath k (altDirs b₁ k)` is equivalent to
containment of `orientedPath k (altDirs b₂ k)`. -/
theorem IsTournament.containsCopy_altDirs_iff_altDirs {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (b₁ b₂ : Bool) (k : ℕ) :
    (orientedPath k (altDirs b₁ k)).ContainsCopy D ↔
      (orientedPath k (altDirs b₂ k)).ContainsCopy D := by
  suffices hflip : ∀ b : Bool,
      (orientedPath k (altDirs (!b) k)).ContainsCopy D ↔
        (orientedPath k (altDirs b k)).ContainsCopy D by
    cases b₁ <;> cases b₂
    · exact Iff.rfl
    · exact hflip true
    · simpa using hflip false
    · exact Iff.rfl
  intro b
  rw [← containsCopy_reverse_iff, orientedPath_altDirs_reverse, Bool.not_not,
    hD.containsCopy_orientedPath_reverse_iff]

private def altCopyOfFun {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ} (f : Fin (k + 1) → V)
    (hinj : Injective f)
    (hadj : ∀ i : Fin k,
      if (if i.val % 2 = 0 then b else !b) then D.Adj (f i.castSucc) (f i.succ)
      else D.Adj (f i.succ) (f i.castSucc)) :
    (orientedPath k (altDirs b k)).Copy D where
  toHom := ⟨f, fun {u v} huv ↦ by
    rw [orientedPath_adj] at huv
    rcases huv with ⟨hu, hv1, hd⟩ | ⟨hv, hu1, hd⟩
    · have hstep := hadj ⟨u.val, hu⟩
      rw [← altDirs_apply b k ⟨u.val, hu⟩] at hstep
      simp only [hd, ↓reduceIte] at hstep
      simpa [show (⟨u.val, hu⟩ : Fin k).castSucc = u from Fin.ext rfl,
        show (⟨u.val, hu⟩ : Fin k).succ = v from Fin.ext hv1.symm] using hstep
    · have hstep := hadj ⟨v.val, hv⟩
      rw [← altDirs_apply b k ⟨v.val, hv⟩] at hstep
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hstep
      simpa [show (⟨v.val, hv⟩ : Fin k).castSucc = v from Fin.ext rfl,
        show (⟨v.val, hv⟩ : Fin k).succ = u from Fin.ext hu1.symm] using hstep⟩
  injective' := hinj

private def revAltCopy {V : Type*} {D : Digraph V} {b : Bool} {k : ℕ}
    (f : (orientedPath k (altDirs b k)).Copy D) :
    (orientedPath k (altDirs (if k % 2 = 0 then b else !b) k)).Copy D :=
  altCopyOfFun (fun i ↦ f i.rev) (f.injective.comp Fin.rev_injective) (fun i ↦ by
    have hdir : (if i.val % 2 = 0 then (if k % 2 = 0 then b else !b)
        else !(if k % 2 = 0 then b else !b)) = !(altDirs b k i.rev) := by
      simpa [altDirs_apply] using (congrFun (not_altDirs_rev b k) i).symm
    have hcs : i.castSucc.rev = i.rev.succ := Fin.rev_castSucc i
    have hsc : i.succ.rev = i.rev.castSucc := Fin.rev_succ i
    rw [hdir, hcs, hsc]
    cases hd : altDirs b k i.rev
    · simp only [Bool.not_false, ↓reduceIte]
      exact f.map_adj ((orientedPath_adj k _ _ _).mpr (.inr ⟨i.rev.isLt, by simp, hd⟩))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact f.map_adj ((orientedPath_adj k _ _ _).mpr (.inl ⟨i.rev.isLt, by simp, hd⟩)))

private lemma card_subtype_eq_ncard {V : Type*} (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard := by
  rw [← Nat.card_eq_fintype_card, ← @Set.ncard_univ S,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  simp

private lemma range_induce_comp_eq {V : Type*} {D : Digraph V} (S : Set V) [Fintype S]
    {k : ℕ} (hk : k + 1 = Fintype.card S) {dirs : Fin k → Bool}
    (f : (orientedPath k dirs).Copy (D.induce S)) :
    Set.range ((Copy.induce D S).comp f) = S := by
  have hbij : Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [Fintype.card_fin, hk]⟩
  ext x
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (f u).property, fun hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hbij.surjective ⟨x, hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

private lemma adj_of_inDegree_eq_zero {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v x : V} (hv : D.inDegree v = 0) (hne : x ≠ v) : D.Adj v x := by
  classical
  refine (hD.adj_or_adj hne.symm).resolve_right fun hxv ↦ ?_
  rw [inDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hv
  exact hv (Finset.mem_univ x) hxv

private lemma induce_inDegree_eq_zero {V : Type*} {D : Digraph V} {S : Set V} [Fintype S]
    (hloop : D.IsLoopless) {v : S} (hall : ∀ x : S, x ≠ v → ¬ D.Adj x.val v.val) :
    (D.induce S).inDegree v = 0 := by
  classical
  rw [inDegree_eq_ncard, Set.ncard_eq_zero]
  ext x; simp only [mem_inNeighborSet_iff, induce_adj, Set.mem_empty_iff_false, iff_false]
  intro hxv
  exact if hne : x = v then hloop.not_adj_self x.val (hne ▸ hxv) else hall x hne hxv

private lemma induce_outDegree_eq_zero {V : Type*} {D : Digraph V} {S : Set V} [Fintype S]
    (hloop : D.IsLoopless) {v : S} (hall : ∀ x : S, x ≠ v → ¬ D.Adj v.val x.val) :
    (D.induce S).outDegree v = 0 := by
  classical
  rw [outDegree_eq_ncard, Set.ncard_eq_zero]
  ext x; simp only [mem_outNeighborSet_iff, induce_adj, Set.mem_empty_iff_false, iff_false]
  intro hvx
  exact if hne : x = v then hloop.not_adj_self x.val (hne ▸ hvx) else hall x hne hvx

private def addSource {W : Type*} (T : Digraph W) : Digraph (Option W) where
  Adj o₁ o₂ := match o₁, o₂ with
    | none, some _ => True
    | some x, some y => T.Adj x y
    | _, _ => False

private instance instDecidableRelAddSourceAdj {W : Type*} {T : Digraph W} [DecidableRel T.Adj] :
    DecidableRel (addSource T).Adj := fun o₁ o₂ ↦
  match o₁, o₂ with
  | none, none => isFalse not_false
  | none, some _ => isTrue trivial
  | some _, none => isFalse not_false
  | some x, some y => inferInstanceAs (Decidable (T.Adj x y))

private def mapAddSourceIso {W : Type*} {T : Digraph W} (α : T.Iso T) :
    (addSource T).Iso (addSource T) where
  toEquiv := α.toEquiv.optionCongr
  map_rel_iff' := fun {o₁ o₂} ↦ by
    cases o₁ <;> cases o₂
    exacts [Iff.rfl, Iff.rfl, Iff.rfl, α.map_rel_iff]

private noncomputable def isoAddSourceOfInDegreeZero {V W : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v : V} (hv : D.inDegree v = 0) {T : Digraph W}
    (φ : (D.induce ({v}ᶜ : Set V)).Iso T) : D.Iso (addSource T) := by
  classical
  let toOpt : V → Option W := fun y ↦ if hy : y = v then none else some (φ ⟨y, hy⟩)
  let fromOpt : Option W → V := fun o ↦ match o with | none => v | some w => (φ.symm w).val
  refine
    { toFun := toOpt
      invFun := fromOpt
      left_inv := fun y ↦ by
        dsimp only [toOpt, fromOpt]
        split_ifs with hy
        · exact hy.symm
        · exact congrArg Subtype.val (φ.symm_apply_apply ⟨y, hy⟩)
      right_inv := fun o ↦ by
        cases o with
        | none => simp [toOpt, fromOpt]
        | some w =>
          have hne : (φ.symm w).val ≠ v := (φ.symm w).property
          dsimp only [toOpt, fromOpt]
          simp only [hne, ↓reduceDIte, Option.some.injEq]
          exact φ.apply_symm_apply w
      map_rel_iff' := fun {x y} ↦ ?_ }
  dsimp only [Equiv.coe_fn_mk, toOpt]
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx hy; simp [addSource, hD.isLoopless.not_adj_self]
  · subst hx; simp only [↓reduceDIte, hy, addSource, true_iff]
    exact adj_of_inDegree_eq_zero hD hv hy
  · subst hy; simp only [hx, ↓reduceDIte, addSource, false_iff]
    exact hD.isOriented (adj_of_inDegree_eq_zero hD hv hx)
  · simp only [hx, hy, ↓reduceDIte, addSource, φ.map_rel_iff, induce_adj]

private lemma exists_copy_addSource_cycThree (b : Bool) :
    ∃ c : (orientedPath 3 (altDirs b 3)).Copy (addSource cycTournamentFinThree),
      c 0 = some 0 := by
  cases b
  · exact ⟨altCopyOfFun ![some 0, none, some 2, some 1] (by decide) (by decide), rfl⟩
  · exact ⟨altCopyOfFun ![some 0, some 1, none, some 2] (by decide) (by decide), rfl⟩

private lemma exists_copy_addSource_regFive (b : Bool) :
    ∃ c : (orientedPath 5 (altDirs b 5)).Copy (addSource regTournamentFive),
      c 0 = some 0 := by
  cases b
  · exact ⟨altCopyOfFun ![some 0, some 3, some 4, none, some 2, some 1] (by decide) (by decide),
      rfl⟩
  · exact ⟨altCopyOfFun ![some 0, some 1, none, some 3, some 2, some 4] (by decide) (by decide),
      rfl⟩

private lemma exists_copy_addSource_paleySeven (b : Bool) :
    ∃ c : (orientedPath 7 (altDirs b 7)).Copy (addSource paleyTournamentSeven),
      c 0 = some 0 := by
  cases b
  · exact ⟨altCopyOfFun ![some 0, some 3, some 4, some 2, some 6, none, some 5, some 1]
      (by decide) (by decide), rfl⟩
  · exact ⟨altCopyOfFun ![some 0, some 1, some 4, some 5, none, some 3, some 2, some 6]
      (by decide) (by decide), rfl⟩

private lemma card_compl_singleton_add_one {V : Type*} [Fintype V] (v : V)
    [Fintype ↑({v}ᶜ : Set V)] : Fintype.card ↑({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  let e : Option ↑({v}ᶜ : Set V) ≃ V :=
    { toFun := fun o ↦ match o with | none => v | some x => x.val
      invFun := fun y ↦ if hy : y = v then none else some ⟨y, hy⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some x =>
          have hx : x.val ≠ v := x.property
          simp [hx]
      right_inv := fun y ↦ by dsimp; split_ifs with hy <;> [exact hy.symm; rfl] }
  simpa [Fintype.card_option] using Fintype.card_congr e

/-- Adjoining a source `v` (`D.inDegree v = 0`) to a Grünbaum exception `D - v` yields spanning
antidirected paths of both alternating parities starting at any prescribed vertex `x ≠ v`. -/
theorem IsGrunbaumException.exists_copy_altDirs_insert_source {V : Type*} [Fintype V]
    {v : V} [Fintype ↑({v}ᶜ : Set V)] {D : Digraph V} (hD : D.IsTournament)
    (hv : D.inDegree v = 0) (hex : (D.induce ({v}ᶜ : Set V)).IsGrunbaumException) {k : ℕ}
    (hk : k + 1 = Fintype.card V) (b : Bool) {x : V} (hxv : x ≠ v) :
    ∃ f : (orientedPath k (altDirs b k)).Copy D, f 0 = x := by
  have hcard_compl := card_compl_singleton_add_one v
  have hk_eq : k = Fintype.card ↑({v}ᶜ : Set V) := by omega
  rw [isGrunbaumException_iff] at hex
  rcases hex with ⟨hc3, ⟨φ⟩⟩ | ⟨hc5, hT5, hb5⟩ | ⟨hc7, ⟨φ⟩⟩
  · have hk3 : k = 3 := hk_eq.trans hc3
    subst hk3
    let ψ := isoAddSourceOfInDegreeZero hD hv φ
    obtain ⟨α, hα⟩ := isVertexTransitive_cycTournamentFinThree 0 (φ ⟨x, hxv⟩)
    obtain ⟨c, hc0⟩ := exists_copy_addSource_cycThree b
    refine ⟨(Copy.ofIso ψ.symm).comp ((Copy.ofIso (mapAddSourceIso α)).comp c), ?_⟩
    have hψx : ψ x = some (φ ⟨x, hxv⟩) := by simp [ψ, isoAddSourceOfInDegreeZero, hxv]
    simp [hc0, mapAddSourceIso, hα, ← hψx]
  · have hk5 : k = 5 := hk_eq.trans hc5
    subst hk5
    obtain ⟨φ⟩ := iso_regTournamentFive_of_isBalanced hc5 hT5 hb5
    let ψ := isoAddSourceOfInDegreeZero hD hv φ
    obtain ⟨α, hα⟩ := isVertexTransitive_regTournamentFive 0 (φ ⟨x, hxv⟩)
    obtain ⟨c, hc0⟩ := exists_copy_addSource_regFive b
    refine ⟨(Copy.ofIso ψ.symm).comp ((Copy.ofIso (mapAddSourceIso α)).comp c), ?_⟩
    have hψx : ψ x = some (φ ⟨x, hxv⟩) := by simp [ψ, isoAddSourceOfInDegreeZero, hxv]
    simp [hc0, mapAddSourceIso, hα, ← hψx]
  · have hk7 : k = 7 := hk_eq.trans hc7
    subst hk7
    let ψ := isoAddSourceOfInDegreeZero hD hv φ
    obtain ⟨α, hα⟩ := isVertexTransitive_paleyTournamentSeven 0 (φ ⟨x, hxv⟩)
    obtain ⟨c, hc0⟩ := exists_copy_addSource_paleySeven b
    refine ⟨(Copy.ofIso ψ.symm).comp ((Copy.ofIso (mapAddSourceIso α)).comp c), ?_⟩
    have hψx : ψ x = some (φ ⟨x, hxv⟩) := by simp [ψ, isoAddSourceOfInDegreeZero, hxv]
    simp [hc0, mapAddSourceIso, hα, ← hψx]

/-- Forward-initial specialization of `IsGrunbaumException.exists_copy_altDirs_insert_source`. -/
theorem IsGrunbaumException.exists_altDirs_true_insert_source {V : Type*} [Fintype V]
    {v : V} [Fintype ↑({v}ᶜ : Set V)] {D : Digraph V} (hD : D.IsTournament)
    (hv : D.inDegree v = 0) (hex : (D.induce ({v}ᶜ : Set V)).IsGrunbaumException) {k : ℕ}
    (hk : k + 1 = Fintype.card V) {x : V} (hxv : x ≠ v) :
    ∃ f : (orientedPath k (altDirs true k)).Copy D, f 0 = x :=
  hex.exists_copy_altDirs_insert_source hD hv hk true hxv

/-- Adjoining a sink `v` (`D.outDegree v = 0`) to a Grünbaum exception `D - v` yields spanning
antidirected paths of both alternating parities starting at any prescribed vertex `x ≠ v`. -/
theorem IsGrunbaumException.exists_copy_altDirs_insert_sink {V : Type*} [Fintype V]
    {v : V} [Fintype ↑({v}ᶜ : Set V)] {D : Digraph V} (hD : D.IsTournament)
    (hv : D.outDegree v = 0) (hex : (D.induce ({v}ᶜ : Set V)).IsGrunbaumException) {k : ℕ}
    (hk : k + 1 = Fintype.card V) (b : Bool) {x : V} (hxv : x ≠ v) :
    ∃ f : (orientedPath k (altDirs b k)).Copy D, f 0 = x := by
  have hex_rev : (D.reverse.induce ({v}ᶜ : Set V)).IsGrunbaumException := by
    rw [← reverse_induce, isGrunbaumException_reverse_iff]; exact hex
  obtain ⟨g, hg0⟩ := hex_rev.exists_copy_altDirs_insert_source
    (isTournament_reverse_iff.mpr hD) (by simpa [inDegree_reverse] using hv) hk (!b) hxv
  refine ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, g.injective⟩, hg0⟩
  have hrev : (orientedPath k (altDirs (!b) k)).Adj j i := by
    rw [← reverse_adj, orientedPath_altDirs_reverse, Bool.not_not]; exact hij
  exact g.map_adj hrev

/-- Induced-subset form of `IsGrunbaumException.exists_copy_altDirs_insert_source`: if `D.induce R`
is a Grünbaum exception and `v ∉ R` dominates every vertex of `R`, then `insert v R` carries an
alternating path copy of either parity starting at any prescribed `x ∈ R`. -/
theorem IsGrunbaumException.exists_copy_altDirs_insert_source_induce {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsTournament) {R : Set V} [Fintype R] {v : V} (hv_not : v ∉ R)
    (hv_src : ∀ y ∈ R, D.Adj v y) (hex : (D.induce R).IsGrunbaumException)
    {k : ℕ} (hk : R.ncard = k) (b : Bool) {x : V} (hx : x ∈ R) :
    ∃ q : (orientedPath k (altDirs b k)).Copy D, Set.range q = insert v R ∧ q 0 = x := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let Rv : Set V := insert v R
  let v' : Rv := ⟨v, Set.mem_insert v R⟩
  have hv'_in : (D.induce Rv).inDegree v' = 0 :=
    induce_inDegree_eq_zero hD.isLoopless fun y hne ↦ by
      rcases y.property with hy_eq | hy_R
      · exact (hne (Subtype.ext hy_eq)).elim
      · exact hD.isOriented (hv_src y.val hy_R)
  let e : R ≃ ↑({v'}ᶜ : Set Rv) :=
    { toFun := fun y ↦ ⟨⟨y.val, Set.mem_insert_of_mem v y.property⟩, fun hEq ↦ by
        have hval : y.val = v := congrArg Subtype.val hEq
        exact hv_not (hval ▸ y.property)⟩
      invFun := fun z ↦ ⟨z.val.val, z.val.property.resolve_left fun hEq ↦ z.property
          (Subtype.ext hEq)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ : (D.induce R).Iso ((D.induce Rv).induce ({v'}ᶜ : Set Rv)) :=
    { toEquiv := e, map_rel_iff' := by simp [induce_adj, e] }
  have hcard_Rv : k + 1 = Fintype.card Rv := by
    rw [card_subtype_eq_ncard, Set.ncard_insert_of_notMem hv_not, hk]
  let x' : Rv := ⟨x, Set.mem_insert_of_mem v hx⟩
  have hx'_ne : x' ≠ v' := fun hEq ↦ hv_not ((show x = v from congrArg Subtype.val hEq) ▸ hx)
  obtain ⟨q₀, hq₀⟩ := (φ.isGrunbaumException_iff.mp hex).exists_copy_altDirs_insert_source
    (hD.induce Rv) hv'_in hcard_Rv b hx'_ne
  exact ⟨(Copy.induce D Rv).comp q₀, range_induce_comp_eq Rv hcard_Rv q₀, congrArg Subtype.val hq₀⟩

private def castAltCopy {V : Type*} {D : Digraph V} {b₁ b₂ : Bool} {k : ℕ} (hb : b₁ = b₂)
    (f : (orientedPath k (altDirs b₁ k)).Copy D) : (orientedPath k (altDirs b₂ k)).Copy D :=
  ⟨⟨f, fun hxy ↦ f.map_adj (hb ▸ hxy)⟩, f.injective⟩

/-- Terminal-endpoint induced-subset form of `IsGrunbaumException.exists_copy_altDirs_insert_sink`:
if `D.induce S` is a Grünbaum exception of order `i` and every vertex of `S` dominates `v ∉ S`,
then `insert v S` carries a copy of `orientedPath i (altDirs true i)` ending at any `x ∈ S`. -/
theorem IsGrunbaumException.exists_copy_altDirs_insert_sink_end_induce {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsTournament) {S : Set V} [Fintype S] {v : V} (hv_not : v ∉ S)
    (hv_sink : ∀ y ∈ S, D.Adj y v) (hex : (D.induce S).IsGrunbaumException)
    {i : ℕ} (hi : S.ncard = i) {x : V} (hx : x ∈ S) :
    ∃ u : (orientedPath i (altDirs true i)).Copy D,
      Set.range u = insert v S ∧ u (Fin.last i) = x := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let Sv : Set V := insert v S
  let v' : Sv := ⟨v, Set.mem_insert v S⟩
  have hv'_out : (D.induce Sv).outDegree v' = 0 :=
    induce_outDegree_eq_zero hD.isLoopless fun y hne ↦ by
      rcases y.property with hy_eq | hy_S
      · exact (hne (Subtype.ext hy_eq)).elim
      · exact hD.isOriented (hv_sink y.val hy_S)
  let e : S ≃ ↑({v'}ᶜ : Set Sv) :=
    { toFun := fun y ↦ ⟨⟨y.val, Set.mem_insert_of_mem v y.property⟩, fun hEq ↦ by
        have hval : y.val = v := congrArg Subtype.val hEq
        exact hv_not (hval ▸ y.property)⟩
      invFun := fun z ↦ ⟨z.val.val, z.val.property.resolve_left fun hEq ↦ z.property
          (Subtype.ext hEq)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ : (D.induce S).Iso ((D.induce Sv).induce ({v'}ᶜ : Set Sv)) :=
    { toEquiv := e, map_rel_iff' := by simp [induce_adj, e] }
  have hcard_Sv : i + 1 = Fintype.card Sv := by
    rw [card_subtype_eq_ncard, Set.ncard_insert_of_notMem hv_not, hi]
  let x' : Sv := ⟨x, Set.mem_insert_of_mem v hx⟩
  have hx'_ne : x' ≠ v' := fun hEq ↦ hv_not ((show x = v from congrArg Subtype.val hEq) ▸ hx)
  obtain ⟨q₀, hq₀⟩ := (φ.isGrunbaumException_iff.mp hex).exists_copy_altDirs_insert_sink
    (hD.induce Sv) hv'_out hcard_Sv false hx'_ne
  have hi_odd : i % 2 ≠ 0 := by
    have hc : Fintype.card S = i := (card_subtype_eq_ncard S).trans hi
    rcases hex.card_eq with h | h | h <;> omega
  let q := (Copy.induce D Sv).comp q₀
  have hqr : Set.range q = Sv := range_induce_comp_eq Sv hcard_Sv q₀
  have hb_eq : (if i % 2 = 0 then false else !false) = true := by simp [hi_odd]
  let u : (orientedPath i (altDirs true i)).Copy D := castAltCopy hb_eq (revAltCopy q)
  refine ⟨u, ?_, ?_⟩
  · have hr : Set.range (revAltCopy q) = Set.range q := by
      ext y; simp only [Set.mem_range, revAltCopy, altCopyOfFun]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, by simpa using hj⟩⟩
    exact hr.trans hqr
  · change q (Fin.last i).rev = x
    rw [Fin.rev_last]
    exact congrArg Subtype.val hq₀

private def bipThreeAdj (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool)
    (i j : Fin 7) : Bool :=
  match i.val, j.val with
  | 1, 0 | 2, 0 | 3, 0 | 0, 4 | 0, 5 | 0, 6 => true
  | 1, 2 | 2, 3 | 3, 1 | 4, 5 | 5, 6 | 6, 4 => true
  | 1, 4 => b00 | 4, 1 => !b00 | 1, 5 => b01 | 5, 1 => !b01 | 1, 6 => b02 | 6, 1 => !b02
  | 2, 4 => b10 | 4, 2 => !b10 | 2, 5 => b11 | 5, 2 => !b11 | 2, 6 => b12 | 6, 2 => !b12
  | 3, 4 => b20 | 4, 3 => !b20 | 3, 5 => b21 | 5, 3 => !b21 | 3, 6 => b22 | 6, 3 => !b22
  | _, _ => false

private def bipThreeDigraph (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : Digraph (Fin 7) where
  Adj i j := bipThreeAdj b00 b01 b02 b10 b11 b12 b20 b21 b22 i j = true

private instance instDecidableRelBipThreeAdj (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) :
    DecidableRel (bipThreeDigraph b00 b01 b02 b10 b11 b12 b20 b21 b22).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (bipThreeAdj _ _ _ _ _ _ _ _ _ i j = true))

private lemma bool_ite_add_not (b : Bool) :
    (if b = true then 1 else 0) + (if !b = true then 1 else 0) = 1 := by
  cases b <;> rfl

private lemma bipThree_altDirs_or_paley (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool)
    (hin : ∀ a : Fin 7, 3 ≤ ∑ u : Fin 7,
      if bipThreeAdj b00 b01 b02 b10 b11 b12 b20 b21 b22 u a = true then 1 else 0) :
    (orientedPath 6 (altDirs true 6)).ContainsCopy
        (bipThreeDigraph b00 b01 b02 b10 b11 b12 b20 b21 b22) ∨
      Nonempty (paleyTournamentSeven.Iso
        (bipThreeDigraph b00 b01 b02 b10 b11 b12 b20 b21 b22)) := by
  have hs1 : (∑ u : Fin 7, if bipThreeAdj b00 b01 b02 b10 b11 b12 b20 b21 b22 u 1 = true
      then 1 else 0) =
      1 + (if !b00 = true then 1 else 0) + (if !b01 = true then 1 else 0) +
        (if !b02 = true then 1 else 0) := by
    rw [Fin.sum_univ_seven]; cases b00 <;> cases b01 <;> cases b02 <;> rfl
  have hs2 : (∑ u : Fin 7, if bipThreeAdj b00 b01 b02 b10 b11 b12 b20 b21 b22 u 2 = true
      then 1 else 0) =
      1 + (if !b10 = true then 1 else 0) + (if !b11 = true then 1 else 0) +
        (if !b12 = true then 1 else 0) := by
    rw [Fin.sum_univ_seven]; cases b10 <;> cases b11 <;> cases b12 <;> rfl
  have hs3 : (∑ u : Fin 7, if bipThreeAdj b00 b01 b02 b10 b11 b12 b20 b21 b22 u 3 = true
      then 1 else 0) =
      1 + (if !b20 = true then 1 else 0) + (if !b21 = true then 1 else 0) +
        (if !b22 = true then 1 else 0) := by
    rw [Fin.sum_univ_seven]; cases b20 <;> cases b21 <;> cases b22 <;> rfl
  have hs4 : (∑ u : Fin 7, if bipThreeAdj b00 b01 b02 b10 b11 b12 b20 b21 b22 u 4 = true
      then 1 else 0) =
      2 + (if b00 = true then 1 else 0) + (if b10 = true then 1 else 0) +
        (if b20 = true then 1 else 0) := by
    rw [Fin.sum_univ_seven]; cases b00 <;> cases b10 <;> cases b20 <;> rfl
  have hs5 : (∑ u : Fin 7, if bipThreeAdj b00 b01 b02 b10 b11 b12 b20 b21 b22 u 5 = true
      then 1 else 0) =
      2 + (if b01 = true then 1 else 0) + (if b11 = true then 1 else 0) +
        (if b21 = true then 1 else 0) := by
    rw [Fin.sum_univ_seven]; cases b01 <;> cases b11 <;> cases b21 <;> rfl
  have hs6 : (∑ u : Fin 7, if bipThreeAdj b00 b01 b02 b10 b11 b12 b20 b21 b22 u 6 = true
      then 1 else 0) =
      2 + (if b02 = true then 1 else 0) + (if b12 = true then 1 else 0) +
        (if b22 = true then 1 else 0) := by
    rw [Fin.sum_univ_seven]; cases b02 <;> cases b12 <;> cases b22 <;> rfl
  have h1 : 3 ≤ 1 + (if !b00 = true then 1 else 0) + (if !b01 = true then 1 else 0) +
      (if !b02 = true then 1 else 0) := hs1 ▸ hin 1
  have h2 : 3 ≤ 1 + (if !b10 = true then 1 else 0) + (if !b11 = true then 1 else 0) +
      (if !b12 = true then 1 else 0) := hs2 ▸ hin 2
  have h3 : 3 ≤ 1 + (if !b20 = true then 1 else 0) + (if !b21 = true then 1 else 0) +
      (if !b22 = true then 1 else 0) := hs3 ▸ hin 3
  have h4 : 3 ≤ 2 + (if b00 = true then 1 else 0) + (if b10 = true then 1 else 0) +
      (if b20 = true then 1 else 0) := hs4 ▸ hin 4
  have h5 : 3 ≤ 2 + (if b01 = true then 1 else 0) + (if b11 = true then 1 else 0) +
      (if b21 = true then 1 else 0) := hs5 ▸ hin 5
  have h6 : 3 ≤ 2 + (if b02 = true then 1 else 0) + (if b12 = true then 1 else 0) +
      (if b22 = true then 1 else 0) := hs6 ▸ hin 6
  have ha00 := bool_ite_add_not b00; have ha01 := bool_ite_add_not b01
  have ha02 := bool_ite_add_not b02; have ha10 := bool_ite_add_not b10
  have ha11 := bool_ite_add_not b11; have ha12 := bool_ite_add_not b12
  have ha20 := bool_ite_add_not b20; have ha21 := bool_ite_add_not b21
  have ha22 := bool_ite_add_not b22
  have hr0 : (b00 = false ∧ b01 = false ∧ b02 = true) ∨
      (b00 = false ∧ b01 = true ∧ b02 = false) ∨
      (b00 = true ∧ b01 = false ∧ b02 = false) := by
    have he1 : 1 + (if !b00 = true then 1 else 0) + (if !b01 = true then 1 else 0) +
        (if !b02 = true then 1 else 0) = 3 := by omega
    cases b00 <;> cases b01 <;> cases b02 <;> simp_all
  have hr1 : (b10 = false ∧ b11 = false ∧ b12 = true) ∨
      (b10 = false ∧ b11 = true ∧ b12 = false) ∨
      (b10 = true ∧ b11 = false ∧ b12 = false) := by
    have he2 : 1 + (if !b10 = true then 1 else 0) + (if !b11 = true then 1 else 0) +
        (if !b12 = true then 1 else 0) = 3 := by omega
    cases b10 <;> cases b11 <;> cases b12 <;> simp_all
  have hr2 : (b20 = false ∧ b21 = false ∧ b22 = true) ∨
      (b20 = false ∧ b21 = true ∧ b22 = false) ∨
      (b20 = true ∧ b21 = false ∧ b22 = false) := by
    have he3 : 1 + (if !b20 = true then 1 else 0) + (if !b21 = true then 1 else 0) +
        (if !b22 = true then 1 else 0) = 3 := by omega
    cases b20 <;> cases b21 <;> cases b22 <;> simp_all
  rcases hr0 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hr1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hr2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at h4 h5 h6
  any_goals omega
  · refine .inr ⟨⟨⟨fun x ↦ (![0, 4, 5, 1, 6, 2, 3] : Fin 7 → Fin 7) ⟨x.val, x.val_lt⟩,
        (![0, 3, 5, 6, 1, 2, 4] : Fin 7 → ZMod 7), (by decide : ∀ x : ZMod 7, _),
        (by decide : ∀ y : Fin 7, _)⟩, fun {x y} ↦ ?_⟩⟩
    revert x y; decide
  · exact .inl ⟨altCopyOfFun ![0, 4, 6, 2, 5, 1, 3] (by decide) (by decide)⟩
  · exact .inl ⟨altCopyOfFun ![0, 4, 6, 3, 5, 2, 1] (by decide) (by decide)⟩
  · refine .inr ⟨⟨⟨fun x ↦ (![0, 4, 5, 3, 6, 1, 2] : Fin 7 → Fin 7) ⟨x.val, x.val_lt⟩,
        (![0, 5, 6, 3, 1, 2, 4] : Fin 7 → ZMod 7), (by decide : ∀ x : ZMod 7, _),
        (by decide : ∀ y : Fin 7, _)⟩, fun {x y} ↦ ?_⟩⟩
    revert x y; decide
  · refine .inr ⟨⟨⟨fun x ↦ (![0, 4, 5, 2, 6, 3, 1] : Fin 7 → Fin 7) ⟨x.val, x.val_lt⟩,
        (![0, 6, 3, 5, 1, 2, 4] : Fin 7 → ZMod 7), (by decide : ∀ x : ZMod 7, _),
        (by decide : ∀ y : Fin 7, _)⟩, fun {x y} ↦ ?_⟩⟩
    revert x y; decide
  · exact .inl ⟨altCopyOfFun ![0, 4, 6, 1, 5, 3, 2] (by decide) (by decide)⟩

/-- Any `7`-vertex tournament `D` of minimum indegree at least `3` containing a vertex `v` whose
induced in-neighborhood and out-neighborhood are both isomorphic to `cycTournamentFinThree` either
contains `orientedPath 6 (altDirs true 6)` or is isomorphic to `paleyTournamentSeven`. -/
theorem IsTournament.containsCopy_altDirs_or_iso_paleyTournamentSeven {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hcard : Fintype.card V = 7)
    (hmin_in : ∀ x : V, 3 ≤ D.inDegree x) {v : V}
    (φ₁ : (D.induce (D.inNeighborSet v)).Iso cycTournamentFinThree)
    (φ₂ : (D.induce (D.outNeighborSet v)).Iso cycTournamentFinThree) :
    (orientedPath 6 (altDirs true 6)).ContainsCopy D ∨ Nonempty (D.Iso paleyTournamentSeven) := by
  classical
  let S₁ : Set V := D.inNeighborSet v
  let S₂ : Set V := D.outNeighborSet v
  have hv_not₁ : v ∉ S₁ := hD.isLoopless.not_adj_self v
  have hv_not₂ : v ∉ S₂ := hD.isLoopless.not_adj_self v
  have hdisj₁₂ : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hD.isOriented hx₁ hx₂
  let t : Fin 3 → V := fun p ↦ (φ₁.symm p).val
  let y : Fin 3 → V := fun q ↦ (φ₂.symm q).val
  have ht_S₁ : ∀ p, t p ∈ S₁ := fun p ↦ (φ₁.symm p).property
  have hy_S₂ : ∀ q, y q ∈ S₂ := fun q ↦ (φ₂.symm q).property
  have ht_inj : Injective t := fun _ _ hp ↦ φ₁.symm.injective (Subtype.ext hp)
  have hy_inj : Injective y := fun _ _ hq ↦ φ₂.symm.injective (Subtype.ext hq)
  let g : Fin 7 → V
    | 0 => v | 1 => t 0 | 2 => t 1 | 3 => t 2 | 4 => y 0 | 5 => y 1 | 6 => y 2
  have hv_ne_t : ∀ p, v ≠ t p := fun p h ↦ hv_not₁ (h ▸ ht_S₁ p)
  have hv_ne_y : ∀ q, v ≠ y q := fun q h ↦ hv_not₂ (h ▸ hy_S₂ q)
  have ht_ne_y : ∀ p q, t p ≠ y q := fun p q h ↦
    Set.disjoint_left.mp hdisj₁₂ (ht_S₁ p) (h ▸ hy_S₂ q)
  have ht_ne : ∀ p q : Fin 3, p ≠ q → t p ≠ t q := fun _ _ hne h ↦ hne (ht_inj h)
  have hy_ne : ∀ p q : Fin 3, p ≠ q → y p ≠ y q := fun _ _ hne h ↦ hne (hy_inj h)
  have hg_inj : Injective g := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [g] at hab
    all_goals first
      | rfl
      | exact False.elim (hv_ne_t _ hab)
      | exact False.elim (hv_ne_t _ hab.symm)
      | exact False.elim (hv_ne_y _ hab)
      | exact False.elim (hv_ne_y _ hab.symm)
      | exact False.elim (ht_ne_y _ _ hab)
      | exact False.elim (ht_ne_y _ _ hab.symm)
      | exact False.elim (ht_ne _ _ (by decide) hab)
      | exact False.elim (hy_ne _ _ (by decide) hab)
  let e : Fin 7 ≃ V := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hcard]⟩)
  let E := bipThreeDigraph
    (decide (D.Adj (t 0) (y 0))) (decide (D.Adj (t 0) (y 1))) (decide (D.Adj (t 0) (y 2)))
    (decide (D.Adj (t 1) (y 0))) (decide (D.Adj (t 1) (y 1))) (decide (D.Adj (t 1) (y 2)))
    (decide (D.Adj (t 2) (y 0))) (decide (D.Adj (t 2) (y 1))) (decide (D.Adj (t 2) (y 2)))
  have ht_adj : ∀ p₁ p₂ : Fin 3, D.Adj (t p₁) (t p₂) ↔ cycTournamentFinThree.Adj p₁ p₂ :=
    fun p₁ p₂ ↦ by simpa [t, induce_adj] using φ₁.symm.map_rel_iff (a := p₁) (b := p₂)
  have hy_adj : ∀ q₁ q₂ : Fin 3, D.Adj (y q₁) (y q₂) ↔ cycTournamentFinThree.Adj q₁ q₂ :=
    fun q₁ q₂ ↦ by simpa [y, induce_adj] using φ₂.symm.map_rel_iff (a := q₁) (b := q₂)
  have hty_not : ∀ p q : Fin 3, D.Adj (y q) (t p) ↔ ¬ D.Adj (t p) (y q) := fun p q ↦
    hD.adj_iff_not_adj fun hEq ↦ Set.disjoint_left.mp hdisj₁₂ (ht_S₁ p) (hEq.symm ▸ hy_S₂ q)
  have ht_nv : ∀ p : Fin 3, ¬ D.Adj v (t p) := fun p ↦ hD.isOriented (ht_S₁ p)
  have hy_nv : ∀ q : Fin 3, ¬ D.Adj (y q) v := fun q ↦ hD.isOriented (hy_S₂ q)
  let ψ : E.Iso D :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        change D.Adj (g a) (g b) ↔ E.Adj a b
        fin_cases a <;> fin_cases b <;> dsimp only [g, E, bipThreeDigraph, bipThreeAdj] <;>
          simp only [ht_adj, hy_adj, hty_not, cycTournamentFinThree_adj,
            hD.isLoopless.not_adj_self, show ∀ p, D.Adj (t p) v from ht_S₁,
            show ∀ q, D.Adj v (y q) from hy_S₂, ht_nv, hy_nv, decide_eq_true_eq,
            Bool.not_eq_true', decide_eq_false_iff_not] <;> decide }
  have hin_E : ∀ a : Fin 7, 3 ≤ ∑ u : Fin 7,
      if bipThreeAdj (decide (D.Adj (t 0) (y 0))) (decide (D.Adj (t 0) (y 1)))
        (decide (D.Adj (t 0) (y 2))) (decide (D.Adj (t 1) (y 0)))
        (decide (D.Adj (t 1) (y 1))) (decide (D.Adj (t 1) (y 2)))
        (decide (D.Adj (t 2) (y 0))) (decide (D.Adj (t 2) (y 1)))
        (decide (D.Adj (t 2) (y 2))) u a = true then 1 else 0 := fun a ↦ by
    have hd : E.inDegree a = D.inDegree (ψ a) := (ψ.inDegree_eq a).symm
    have hi := hmin_in (ψ a)
    rw [← hd, inDegree_eq_card_filter, Finset.card_filter] at hi
    exact hi.trans (Finset.sum_le_sum fun u _ ↦ by
      dsimp only [E, bipThreeDigraph]; exact le_rfl)
  rcases bipThree_altDirs_or_paley _ _ _ _ _ _ _ _ _ hin_E with hc | hφ
  · obtain ⟨c⟩ := hc; exact .inl ⟨(Copy.ofIso ψ).comp c⟩
  · obtain ⟨φP⟩ := hφ; exact .inr ⟨ψ.symm.trans φP.symm⟩

end ExtensionsAndDichotomy

end Digraph
