module

public import Init.Data.Nat.Bitwise.Lemmas
public import PaperLib.Combinatorics.Digraph.Grundy
public import PaperLib.Combinatorics.ImpartialGame.MisereGrundy
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Multiset.Fold
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.SetTheory.Cardinal.Finite

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Multiset Disjunctive Sums, Plambeck–Siegel Misère Quotients, and Misère-Tame Games

This module develops the multiset disjunctive-sum, algebraic quotient, and misère-tame theory of
impartial games on directed graphs (`Digraph V`) under standard Lean axioms, building on
`PaperLib.Combinatorics.ImpartialGame.Misere`,
`PaperLib.Combinatorics.ImpartialGame.MisereGrundy`, and
`PaperLib.Combinatorics.Digraph.Grundy`:

1. **Forward-closed induced subdigraph and misère existential helpers**:
   `Digraph.isMiserePPosition_iff_exists_and_forall`, `Digraph.Induce.isOutLocallyFinite`, and
   `Digraph.Induce.isSink_iff` (building on `Digraph.Induce.grundy_eq` from
   `PaperLib.Combinatorics.ImpartialGame.MisereGrundy`).
2. **Multiset disjunctive sums and Plambeck–Siegel misère quotients**:
   `Digraph.multisetSum` on `Multiset V` without `DecidableEq V`, preservation of reverse
   well-foundedness and out-local finiteness, bridges to `Digraph.piCartesianSum` via
   `Digraph.tupleToMultiset`, the misère congruence `Digraph.misereEquiv` / `Digraph.misereAddCon`,
   the commutative quotient monoid `Digraph.MisereQuotient` with `Digraph.toMisereQuotient`,
   `Digraph.posToMisereQuotient`, `Digraph.misereLossSet`, separability
   `Digraph.misereQuotient_eq_iff`, and the universal reduced bipartite monoid isomorphism
   `Digraph.MisereQuotient.mulEquivOfReduced`.
3. **Misère-tame games, Bouton's misère theorem, and Plambeck quotient finiteness**:
   `Digraph.IsMisereTame`, `Digraph.nimHeap_isMisereTame`, `Digraph.Induce.isMisereTame`,
   `Digraph.multisetGrundyXor`, `Digraph.grundy_multisetSum`, Bouton's misère theorem on
   heterogeneous tame `piCartesianSum` families and `G.multisetSum`, Plambeck's bounded tame
   quotient finiteness and `2 ^ k + 2` cardinality bound
   (`Digraph.finite_misereQuotient_of_isMisereTame`,
   `Digraph.card_misereQuotient_le_of_isMisereTame`),
   and concrete `Fin 4` witnesses (`Digraph.tameZeroOneDigraph` and Conway's fickle game
   `Digraph.fickleZeroTwoDigraph`).

## Main declarations

- `Digraph.isMiserePPosition_iff_exists_and_forall`, `Digraph.Induce.isOutLocallyFinite`,
  `Digraph.Induce.isSink_iff`
- `Digraph.multisetSum`, `Digraph.multisetSum_adj_add_iff`, `Digraph.multisetSum_wellFounded_flip`,
  `Digraph.IsOutLocallyFinite.multisetSum`, `Digraph.tupleToMultiset`,
  `Digraph.piCartesianSum_grundy_fin`, `Digraph.piCartesianSum_isPPosition_iff_multisetSum`,
  `Digraph.piCartesianSum_isMiserePPosition_iff_multisetSum`
- `Digraph.misereEquiv`, `Digraph.misereAddCon`, `Digraph.MisereQuotient`,
  `Digraph.toMisereQuotient`, `Digraph.posToMisereQuotient`, `Digraph.misereLossSet`,
  `Digraph.misereQuotient_eq_iff`, `Digraph.MisereQuotient.mulEquivOfReduced`
- `Digraph.IsMisereTame`, `Digraph.nimHeap_isMisereTame`, `Digraph.Induce.isMisereTame`,
  `Digraph.multisetGrundyXor`, `Digraph.grundy_multisetSum`,
  `Digraph.piCartesianSum_isMiserePPosition_iff_of_isMisereTame`,
  `Digraph.multisetSum_isMiserePPosition_iff_of_isMisereTame`,
  `Digraph.finite_misereQuotient_of_isMisereTame`, `Digraph.card_misereQuotient_le_of_isMisereTame`,
  `Digraph.tameZeroOneDigraph`, `Digraph.fickleZeroTwoDigraph`,
  `Digraph.grundy_fickleZeroTwoDigraph`, `Digraph.fickleZeroTwoDigraph_refutes_tame_bouton`

## References

* Arnav Garg, *Impartial Combinatorial Games and the Nuclear Escalation Ladder*,
  arXiv:2606.29015 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Relation Set

namespace Digraph

/-! ### 1. Forward-Closed Induced Subdigraph and Misère Existential Helpers -/

section InduceHelpers
variable {V : Type*}

/-- Existential-universal characterization of `Digraph.IsMiserePPosition`. -/
theorem isMiserePPosition_iff_exists_and_forall {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {s : V} :
    G.IsMiserePPosition hwf s ↔
      (∃ t : V, G.Adj s t) ∧ ∀ t : V, G.Adj s t → ¬ G.IsMiserePPosition hwf t := by
  rw [isMiserePPosition_iff]
  exact and_congr_left'
    ⟨fun h ↦ by_contra fun hne ↦ h fun t hst ↦ hne ⟨t, hst⟩, fun ⟨t, hst⟩ h ↦ h t hst⟩

/-- Every induced subdigraph `G.induce S` of an out-locally finite digraph `G` is out-locally
finite. -/
theorem Induce.isOutLocallyFinite {G : Digraph V} (hfin : G.IsOutLocallyFinite) (S : Set V) :
    (G.induce S).IsOutLocallyFinite := hfin.induce S

/-- On a forward-closed vertex subset `S`, `x : S` is a sink in `G.induce S` if and only if `x.1`
is a sink in `G`. -/
theorem Induce.isSink_iff {G : Digraph V} {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S) (x : S) :
    (G.induce S).IsSink x ↔ G.IsSink x.val :=
  ⟨fun hx t hxt ↦ hx ⟨t, hS x.property hxt⟩ (induce_adj.mpr hxt),
    fun hx y hxy ↦ hx y.val (induce_adj.mp hxy)⟩

end InduceHelpers

/-! ### 2. Multiset Disjunctive Sums and Plambeck–Siegel Misère Quotients -/

section MultisetSumAndQuotient
variable {V : Type*}

/-- The *multiset disjunctive sum* `G.multisetSum` of `G : Digraph V` on `Multiset V`, stepping one
component `u → v` while leaving the remaining multiset `C` unchanged (requiring no
`[DecidableEq V]`). -/
def multisetSum (G : Digraph V) : Digraph (Multiset V) where
  Adj M M' := ∃ u v : V, ∃ C : Multiset V, M = u ::ₘ C ∧ G.Adj u v ∧ M' = v ::ₘ C

/-- Definitional unfolding of `Digraph.multisetSum`. -/
lemma multisetSum_def (G : Digraph V) :
    G.multisetSum =
      ⟨fun M M' ↦ ∃ u v : V, ∃ C : Multiset V, M = u ::ₘ C ∧ G.Adj u v ∧ M' = v ::ₘ C⟩ := rfl

/-- Adjacency characterization in `G.multisetSum`. -/
@[simp, grind =]
theorem multisetSum_adj_iff {G : Digraph V} {M M' : Multiset V} :
    G.multisetSum.Adj M M' ↔
      ∃ u v : V, ∃ C : Multiset V, M = u ::ₘ C ∧ G.Adj u v ∧ M' = v ::ₘ C := .rfl

/-- Stepping in the left summand `M₁ → M₁'` induces `M₁ + M₂ → M₁' + M₂` in `G.multisetSum`. -/
theorem multisetSum_adj_add_left {G : Digraph V} {M₁ M₁' : Multiset V}
    (h : G.multisetSum.Adj M₁ M₁') (M₂ : Multiset V) :
    G.multisetSum.Adj (M₁ + M₂) (M₁' + M₂) := by
  rcases h with ⟨u, v, C, rfl, huv, rfl⟩
  exact ⟨u, v, C + M₂, Multiset.cons_add u C M₂, huv, Multiset.cons_add v C M₂⟩

/-- Stepping in the right summand `M₂ → M₂'` induces `M₁ + M₂ → M₁ + M₂'` in `G.multisetSum`. -/
theorem multisetSum_adj_add_right {G : Digraph V} (M₁ : Multiset V) {M₂ M₂' : Multiset V}
    (h : G.multisetSum.Adj M₂ M₂') :
    G.multisetSum.Adj (M₁ + M₂) (M₁ + M₂') := by
  rcases h with ⟨u, v, C, rfl, huv, rfl⟩
  exact ⟨u, v, M₁ + C, Multiset.add_cons u M₁ C, huv, Multiset.add_cons v M₁ C⟩

private lemma multiset_add_eq_cons {M₁ M₂ C : Multiset V} {u : V} (h : M₁ + M₂ = u ::ₘ C) :
    (∃ C₁ : Multiset V, M₁ = u ::ₘ C₁ ∧ C = C₁ + M₂) ∨
      (∃ C₂ : Multiset V, M₂ = u ::ₘ C₂ ∧ C = M₁ + C₂) := by
  induction M₁ using Multiset.induction_on generalizing C with
  | empty => exact .inr ⟨C, by simpa using h, (Multiset.zero_add C).symm⟩
  | cons a S ih =>
    rw [Multiset.cons_add, Multiset.cons_eq_cons] at h
    rcases h with ⟨rfl, hSC⟩ | ⟨_, D, hSD, rfl⟩
    · exact .inl ⟨S, rfl, hSC.symm⟩
    · rcases ih hSD with ⟨C₁, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
      · exact .inl ⟨a ::ₘ C₁, Multiset.cons_swap a u C₁, (Multiset.cons_add a C₁ M₂).symm⟩
      · exact .inr ⟨C₂, rfl, (Multiset.cons_add a S C₂).symm⟩

/-- Every move from `M₁ + M₂` in `G.multisetSum` steps either in `M₁` or in `M₂`. -/
theorem multisetSum_adj_add_iff {G : Digraph V} {M₁ M₂ N : Multiset V} :
    G.multisetSum.Adj (M₁ + M₂) N ↔
      (∃ M₁' : Multiset V, G.multisetSum.Adj M₁ M₁' ∧ N = M₁' + M₂) ∨
        (∃ M₂' : Multiset V, G.multisetSum.Adj M₂ M₂' ∧ N = M₁ + M₂') := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, C, hsum, huv, rfl⟩
    rcases multiset_add_eq_cons hsum with ⟨C₁, rfl, rfl⟩ | ⟨C₂, rfl, rfl⟩
    · exact .inl ⟨v ::ₘ C₁, ⟨u, v, C₁, rfl, huv, rfl⟩, (Multiset.cons_add v C₁ M₂).symm⟩
    · exact .inr ⟨v ::ₘ C₂, ⟨u, v, C₂, rfl, huv, rfl⟩, (Multiset.add_cons v M₁ C₂).symm⟩
  · rintro (⟨M₁', h1, rfl⟩ | ⟨M₂', h2, rfl⟩)
    · exact multisetSum_adj_add_left h1 M₂
    · exact multisetSum_adj_add_right M₁ h2

/-- Moves from `{u}` in `G.multisetSum` correspond bijectively to moves from `u` in `G`. -/
theorem multisetSum_adj_singleton_iff {G : Digraph V} {u : V} {N : Multiset V} :
    G.multisetSum.Adj {u} N ↔ ∃ v : V, G.Adj u v ∧ N = {v} := by
  constructor
  · rintro ⟨u', v, C, h1, huv, rfl⟩
    rw [← Multiset.cons_zero u, Multiset.cons_eq_cons] at h1
    rcases h1 with ⟨rfl, hC⟩ | ⟨_, _, h0, _⟩
    · subst hC; exact ⟨v, huv, rfl⟩
    · exact (Multiset.zero_ne_cons h0).elim
  · rintro ⟨v, huv, rfl⟩
    exact ⟨u, v, 0, rfl, huv, rfl⟩

/-- The empty multiset `0` is a sink in `G.multisetSum`. -/
@[simp]
theorem multisetSum_isSink_zero {G : Digraph V} : G.multisetSum.IsSink (0 : Multiset V) :=
  fun _ ⟨_, _, _, h0, _, _⟩ ↦ Multiset.zero_ne_cons h0

/-- A multiset `M` is a sink in `G.multisetSum` if and only if every `u ∈ M` is a sink in `G`. -/
theorem multisetSum_isSink_iff {G : Digraph V} {M : Multiset V} :
    G.multisetSum.IsSink M ↔ ∀ u ∈ M, G.IsSink u := by
  constructor
  · intro hM u huM v huv
    obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem huM
    exact hM (v ::ₘ C) ⟨u, v, C, rfl, huv, rfl⟩
  · rintro hall _ ⟨u, v, C, rfl, huv, rfl⟩
    exact hall u (Multiset.mem_cons_self u C) v huv

/-- If `flip G.Adj` is well-founded, then `flip G.multisetSum.Adj` is well-founded. -/
theorem multisetSum_wellFounded_flip {G : Digraph V} (hwf : WellFounded (flip G.Adj)) :
    WellFounded (flip G.multisetSum.Adj) := by
  have hcons : ∀ (u : V) {C : Multiset V},
      Acc (flip G.multisetSum.Adj) C → Acc (flip G.multisetSum.Adj) (u ::ₘ C) := by
    intro u
    induction u using hwf.induction with
    | h u ihu =>
      intro C hAccC
      induction hAccC with
      | intro C hC ihC' =>
        refine Acc.intro (u ::ₘ C) fun N hadj ↦ ?_
        rw [flip, ← Multiset.singleton_add, multisetSum_adj_add_iff] at hadj
        rcases hadj with ⟨M₁', h1, rfl⟩ | ⟨C', h2, rfl⟩
        · obtain ⟨v, huv, rfl⟩ := multisetSum_adj_singleton_iff.mp h1
          exact ihu v huv (Acc.intro C hC)
        · exact ihC' C' h2
  exact ⟨fun M ↦ Multiset.induction_on M
    (Acc.intro 0 fun M' hadj ↦ (multisetSum_isSink_zero M' hadj).elim)
    fun u _ ihC ↦ hcons u ihC⟩

/-- If `G` is out-locally finite, then `G.multisetSum` is out-locally finite. -/
theorem IsOutLocallyFinite.multisetSum {G : Digraph V} (hfin : G.IsOutLocallyFinite) :
    G.multisetSum.IsOutLocallyFinite := by
  intro M
  induction M using Multiset.induction_on with
  | empty => exact Set.finite_empty.subset fun N hN ↦ (multisetSum_isSink_zero N hN).elim
  | cons u C ih =>
    refine (((hfin u).image fun v ↦ v ::ₘ C).union (ih.image fun C' ↦ u ::ₘ C')).subset ?_
    intro N hN
    rw [mem_outNeighborSet_iff, ← Multiset.singleton_add, multisetSum_adj_add_iff] at hN
    rcases hN with ⟨M₁', h1, rfl⟩ | ⟨C', h2, rfl⟩
    · obtain ⟨v, huv, rfl⟩ := multisetSum_adj_singleton_iff.mp h1
      exact .inl ⟨v, huv, rfl⟩
    · exact .inr ⟨C', h2, rfl⟩

/-- `{v}` is a misère P-position in `G.multisetSum` if and only if `v` is a misère P-position in
`G`. -/
theorem multisetSum_isMiserePPosition_singleton_iff {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (v : V) :
    G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) {v} ↔
      G.IsMiserePPosition hwf v := by
  induction v using hwf.induction with
  | h v ih =>
    rw [isMiserePPosition_iff_exists_and_forall, isMiserePPosition_iff_exists_and_forall]
    constructor
    · rintro ⟨⟨N, hN⟩, hall⟩
      obtain ⟨w, hvw, rfl⟩ := multisetSum_adj_singleton_iff.mp hN
      exact ⟨⟨w, hvw⟩, fun t hvt ↦ (ih t hvt).not.mp
        (hall {t} (multisetSum_adj_singleton_iff.mpr ⟨t, hvt, rfl⟩))⟩
    · rintro ⟨⟨w, hvw⟩, hall⟩
      refine ⟨⟨{w}, multisetSum_adj_singleton_iff.mpr ⟨w, hvw, rfl⟩⟩, fun N hN ↦ ?_⟩
      obtain ⟨t, hvt, rfl⟩ := multisetSum_adj_singleton_iff.mp hN
      exact (ih t hvt).not.mpr (hall t hvt)

/-- Conversion of a `Fin k`-tuple `r : Fin k → V` into `Multiset.ofList (List.ofFn r)`. -/
def tupleToMultiset {k : ℕ} (r : Fin k → V) : Multiset V :=
  Multiset.ofList (List.ofFn r)

/-- Definitional unfolding of `Digraph.tupleToMultiset`. -/
lemma tupleToMultiset_def {k : ℕ} (r : Fin k → V) :
    tupleToMultiset r = Multiset.ofList (List.ofFn r) := rfl

/-- `tupleToMultiset` of a `Fin 0` tuple is `0`. -/
@[simp, grind =]
theorem tupleToMultiset_zero (r : Fin 0 → V) : tupleToMultiset r = 0 := rfl

/-- `tupleToMultiset` on `Fin (k + 1)` splits off `r 0` via `::ₘ`. -/
@[simp, grind =]
theorem tupleToMultiset_succ {k : ℕ} (r : Fin (k + 1) → V) :
    tupleToMultiset r = r 0 ::ₘ tupleToMultiset (fun i : Fin k ↦ r i.succ) := by
  simp [tupleToMultiset, List.ofFn_succ]

/-- Membership in `tupleToMultiset r` holds if and only if the element appears at some index of `r`.
-/
@[simp, grind =]
theorem mem_tupleToMultiset_iff {k : ℕ} {r : Fin k → V} {u : V} :
    u ∈ tupleToMultiset r ↔ ∃ i : Fin k, r i = u := by
  simp [tupleToMultiset]

private def piCartesianSumFinSuccIsoCartSum {k : ℕ} {W : Fin (k + 1) → Type*}
    (D : ∀ i : Fin (k + 1), Digraph (W i)) :
    (piCartesianSum D).Iso ((D 0).cartSum (piCartesianSum fun i : Fin k ↦ D i.succ)) where
  toEquiv := (Fin.consEquiv W).symm
  map_rel_iff' := by
    intro x y
    simp only [Fin.consEquiv_symm_apply, cartSum_adj_iff, piCartesianSum_adj, funext_iff]
    constructor
    · rintro (⟨h0, htail⟩ | ⟨h0, i, hi, hrest⟩)
      · refine ⟨0, h0, fun j hj ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hj
        exact (htail m).symm
      · refine ⟨i.succ, hi, Fin.cases (fun _ ↦ h0.symm) fun m hm ↦ ?_⟩
        exact hrest m fun hmi ↦ hm (congrArg Fin.succ hmi)
    · rintro ⟨i, hi, hrest⟩
      refine Fin.cases ?_ ?_ i hi hrest
      · exact fun h0 hrest0 ↦ .inl ⟨h0, fun m ↦ (hrest0 m.succ (Fin.succ_ne_zero m)).symm⟩
      · exact fun m hm hrestm ↦ .inr ⟨(hrestm 0 (Fin.succ_ne_zero m).symm).symm, m, hm,
          fun j hj ↦ hrestm j.succ (Fin.succ_inj.ne.mpr hj)⟩

/-- On a `Fin k`-indexed family of digraphs with well-founded reverse move relations,
`flip (piCartesianSum D).Adj` is well-founded. -/
theorem piCartesianSum_wellFounded_flip_fin {k : ℕ} {W : Fin k → Type*}
    {D : ∀ i : Fin k, Digraph (W i)} (hwf : ∀ i : Fin k, WellFounded (flip (D i).Adj)) :
    WellFounded (flip (piCartesianSum D).Adj) := by
  induction k with
  | zero => exact ⟨fun x ↦ Acc.intro x fun _ ⟨i, _⟩ ↦ Fin.elim0 i⟩
  | succ k ih =>
    let ψ : ((D 0).cartSum (piCartesianSum fun i : Fin k ↦ D i.succ)).Iso (piCartesianSum D) :=
      (piCartesianSumFinSuccIsoCartSum D).symm
    exact ψ.wellFounded_flip (cartSum_wellFounded_flip (hwf 0) (ih fun i ↦ hwf i.succ))

/-- On a `Fin k`-indexed family of out-locally finite digraphs, `piCartesianSum D` is out-locally
finite. -/
theorem piCartesianSum_isOutLocallyFinite_fin {k : ℕ} {W : Fin k → Type*}
    {D : ∀ i : Fin k, Digraph (W i)} (hfin : ∀ i : Fin k, (D i).IsOutLocallyFinite) :
    (piCartesianSum D).IsOutLocallyFinite := by
  induction k with
  | zero => exact fun _ ↦ Set.finite_empty.subset fun _ ⟨i, _⟩ ↦ Fin.elim0 i
  | succ k ih =>
    exact (piCartesianSumFinSuccIsoCartSum D).isOutLocallyFinite_iff.mpr
      ((hfin 0).cartSum (ih fun i ↦ hfin i.succ))

/-- **Sprague–Grundy Theorem for `Fin k`-Indexed Disjunctive Sums.** On a `Fin k`-indexed family of
well-founded out-locally finite game digraphs, `(piCartesianSum D).grundy` equals the bitwise XOR
fold of the component Grundy values. -/
@[simp, grind =]
theorem piCartesianSum_grundy_fin {k : ℕ} {W : Fin k → Type*} {D : ∀ i : Fin k, Digraph (W i)}
    (hwf : ∀ i : Fin k, WellFounded (flip (D i).Adj))
    (hfin : ∀ i : Fin k, (D i).IsOutLocallyFinite)
    (hwfPi : WellFounded (flip (piCartesianSum D).Adj))
    (hfinPi : (piCartesianSum D).IsOutLocallyFinite) (r : ∀ i : Fin k, W i) :
    (piCartesianSum D).grundy hwfPi hfinPi r =
      (List.ofFn fun i : Fin k ↦ (D i).grundy (hwf i) (hfin i) (r i)).foldr (· ^^^ ·) 0 := by
  have hgPi : (piCartesianSum D).IsGrundy
      (fun x ↦ (List.ofFn fun i : Fin k ↦ (D i).grundy (hwf i) (hfin i) (x i)).foldr (· ^^^ ·) 0) :=
    IsGrundy.piCartesianSum_fin fun i ↦ isGrundy_iff.mpr
      ⟨fun {_ _} hxy ↦ grundy_ne_of_adj hxy, fun _ _ hk ↦ exists_adj_grundy_eq hk⟩
  induction r using hwfPi.induction with
  | h r ih =>
    refine grundy_eq_iff.mpr ⟨fun r' hrr' ↦ ih r' hrr' ▸ hgPi.ne_of_adj hrr', fun b hb ↦ ?_⟩
    obtain ⟨r', hrr', hgr'⟩ := hgPi.exists_adj_of_lt hb
    exact ⟨r', hrr', (ih r' hrr').trans hgr'⟩

private lemma multisetSum_adj_tupleToMultiset {k : ℕ} {G : Digraph V} {r r' : Fin k → V}
    (hadj : (piCartesianSum fun _ : Fin k ↦ G).Adj r r') :
    G.multisetSum.Adj (tupleToMultiset r) (tupleToMultiset r') := by
  induction k with
  | zero => obtain ⟨i, _⟩ := hadj; exact Fin.elim0 i
  | succ k ih =>
    rw [tupleToMultiset_succ, tupleToMultiset_succ]
    obtain ⟨i, hi, hrest⟩ := hadj
    refine Fin.cases ?_ ?_ i hi hrest
    · intro h0 hrest0
      have htail : (fun j : Fin k ↦ r' j.succ) = fun j : Fin k ↦ r j.succ :=
        funext fun j ↦ hrest0 j.succ (Fin.succ_ne_zero j)
      exact htail ▸ ⟨r 0, r' 0, _, rfl, h0, rfl⟩
    · intro j hj hrestj
      rw [hrestj 0 (Fin.succ_ne_zero j).symm, ← Multiset.singleton_add, ← Multiset.singleton_add]
      exact multisetSum_adj_add_right {r 0}
        (ih ⟨j, hj, fun m hm ↦ hrestj m.succ (Fin.succ_inj.ne.mpr hm)⟩)

private lemma exists_piCartesianSum_adj_of_multisetSum_adj_tupleToMultiset {k : ℕ} {G : Digraph V}
    {r : Fin k → V} {M' : Multiset V} (hadj : G.multisetSum.Adj (tupleToMultiset r) M') :
    ∃ r' : Fin k → V, (piCartesianSum fun _ : Fin k ↦ G).Adj r r' ∧ tupleToMultiset r' = M' := by
  induction k generalizing M' with
  | zero => exact (multisetSum_isSink_zero M' (tupleToMultiset_zero r ▸ hadj)).elim
  | succ k ih =>
    rw [tupleToMultiset_succ, ← Multiset.singleton_add, multisetSum_adj_add_iff] at hadj
    rcases hadj with ⟨M₁', h1, rfl⟩ | ⟨C', h2, rfl⟩
    · obtain ⟨v, huv, rfl⟩ := multisetSum_adj_singleton_iff.mp h1
      refine ⟨Fin.cons v (fun j : Fin k ↦ r j.succ), ⟨0, by simpa using huv, fun j hj ↦ ?_⟩, ?_⟩
      · obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hj; simp
      · rw [tupleToMultiset_succ, Multiset.singleton_add]; simp
    · obtain ⟨t', ⟨j, hj, hrest⟩, rfl⟩ := ih h2
      refine ⟨Fin.cons (r 0) t', ⟨j.succ, by simpa using hj, ?_⟩, ?_⟩
      · refine Fin.cases (fun _ ↦ by simp) fun m hm ↦ ?_
        simpa using hrest m fun hmj ↦ hm (congrArg Fin.succ hmj)
      · rw [tupleToMultiset_succ, Multiset.singleton_add]; simp

/-- A position tuple `r : Fin k → V` is a normal-play P-position in `piCartesianSum (fun _ ↦ G)` if
and only if `tupleToMultiset r` is a normal-play P-position in `G.multisetSum`. -/
theorem piCartesianSum_isPPosition_iff_multisetSum {k : ℕ} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj))
    (hwfPi : WellFounded (flip (piCartesianSum fun _ : Fin k ↦ G).Adj)) (r : Fin k → V) :
    (piCartesianSum fun _ : Fin k ↦ G).IsPPosition hwfPi r ↔
      G.multisetSum.IsPPosition (multisetSum_wellFounded_flip hwf) (tupleToMultiset r) := by
  induction r using hwfPi.induction with
  | h r ih =>
    rw [isPPosition_iff, isPPosition_iff]
    refine ⟨fun hr M' hadj ↦ ?_,
      fun hM r' hrr' ↦ (ih r' hrr').not.mpr
        (hM (tupleToMultiset r') (multisetSum_adj_tupleToMultiset hrr'))⟩
    obtain ⟨r', hrr', rfl⟩ := exists_piCartesianSum_adj_of_multisetSum_adj_tupleToMultiset hadj
    exact (ih r' hrr').not.mp (hr r' hrr')

/-- A position tuple `r : Fin k → V` is a misère P-position in `piCartesianSum (fun _ ↦ G)` if and
only if `tupleToMultiset r` is a misère P-position in `G.multisetSum`. -/
theorem piCartesianSum_isMiserePPosition_iff_multisetSum {k : ℕ} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj))
    (hwfPi : WellFounded (flip (piCartesianSum fun _ : Fin k ↦ G).Adj)) (r : Fin k → V) :
    (piCartesianSum fun _ : Fin k ↦ G).IsMiserePPosition hwfPi r ↔
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) (tupleToMultiset r) := by
  induction r using hwfPi.induction with
  | h r ih =>
    rw [isMiserePPosition_iff_exists_and_forall, isMiserePPosition_iff_exists_and_forall]
    constructor
    · rintro ⟨⟨r₀, hrr₀⟩, hall⟩
      refine ⟨⟨tupleToMultiset r₀, multisetSum_adj_tupleToMultiset hrr₀⟩, fun M' hadj ↦ ?_⟩
      obtain ⟨r', hrr', rfl⟩ := exists_piCartesianSum_adj_of_multisetSum_adj_tupleToMultiset hadj
      exact (ih r' hrr').not.mp (hall r' hrr')
    · rintro ⟨⟨M₀, hadj₀⟩, hall⟩
      obtain ⟨r₀, hrr₀, _⟩ := exists_piCartesianSum_adj_of_multisetSum_adj_tupleToMultiset hadj₀
      exact ⟨⟨r₀, hrr₀⟩, fun r' hrr' ↦
        (ih r' hrr').not.mpr (hall (tupleToMultiset r') (multisetSum_adj_tupleToMultiset hrr'))⟩

/-- **Plambeck–Siegel Misère Indistinguishability.** Two multiset positions `M₁, M₂ : Multiset V`
are misère-indistinguishable (`G.misereEquiv hwf M₁ M₂`) if `M₁ + Z` and `M₂ + Z` have identical
misère P-position status in `G.multisetSum` for every context `Z : Multiset V`. -/
def misereEquiv (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (M₁ M₂ : Multiset V) : Prop :=
  ∀ Z : Multiset V,
    G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) (M₁ + Z) ↔
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) (M₂ + Z)

/-- Definitional unfolding of `Digraph.misereEquiv`. -/
lemma misereEquiv_def (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (M₁ M₂ : Multiset V) :
    G.misereEquiv hwf M₁ M₂ =
      ∀ Z : Multiset V,
        G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) (M₁ + Z) ↔
          G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) (M₂ + Z) := rfl

/-- Characterization of `Digraph.misereEquiv`. -/
@[simp, grind =] theorem misereEquiv_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {M₁ M₂ : Multiset V} :
    G.misereEquiv hwf M₁ M₂ ↔
      ∀ Z : Multiset V,
        G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) (M₁ + Z) ↔
          G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) (M₂ + Z) := .rfl

/-- `Digraph.misereEquiv` is reflexive. -/
theorem misereEquiv_refl {G : Digraph V} {hwf : WellFounded (flip G.Adj)} (M : Multiset V) :
    G.misereEquiv hwf M M := fun _ ↦ .rfl

/-- `Digraph.misereEquiv` is symmetric. -/
theorem misereEquiv_symm {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {M₁ M₂ : Multiset V}
    (h : G.misereEquiv hwf M₁ M₂) : G.misereEquiv hwf M₂ M₁ := fun Z ↦ (h Z).symm

/-- `Digraph.misereEquiv` is transitive. -/
theorem misereEquiv_trans {G : Digraph V} {hwf : WellFounded (flip G.Adj)} {M₁ M₂ M₃ : Multiset V}
    (h₁₂ : G.misereEquiv hwf M₁ M₂) (h₂₃ : G.misereEquiv hwf M₂ M₃) :
    G.misereEquiv hwf M₁ M₃ := fun Z ↦ (h₁₂ Z).trans (h₂₃ Z)

/-- `Digraph.misereEquiv` is compatible with multiset addition. -/
theorem misereEquiv_add {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {M₁ M₁' M₂ M₂' : Multiset V} (h₁ : G.misereEquiv hwf M₁ M₁') (h₂ : G.misereEquiv hwf M₂ M₂') :
    G.misereEquiv hwf (M₁ + M₂) (M₁' + M₂') := fun Z ↦ by
  rw [add_assoc, h₁ (M₂ + Z), add_left_comm, h₂ (M₁' + Z), add_left_comm, add_assoc]

/-- The additive congruence relation on `Multiset V` defined by `Digraph.misereEquiv`. -/
def misereAddCon (G : Digraph V) (hwf : WellFounded (flip G.Adj)) : AddCon (Multiset V) where
  r := G.misereEquiv hwf
  iseqv := by exact ⟨misereEquiv_refl, misereEquiv_symm, misereEquiv_trans⟩
  add' := by intro _ _ _ _ h₁ h₂; exact misereEquiv_add h₁ h₂

/-- Two multisets are related by `G.misereAddCon hwf` if and only if they satisfy `G.misereEquiv`.
-/
@[simp, grind =] theorem misereAddCon_rel {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {M₁ M₂ : Multiset V} : G.misereAddCon hwf M₁ M₂ ↔ G.misereEquiv hwf M₁ M₂ := .rfl

/-- The **Plambeck–Siegel misère quotient monoid** $\mathcal{Q}(G)$ of a well-founded game digraph
`G`, written multiplicatively as `Multiplicative (G.misereAddCon hwf).Quotient`. -/
def MisereQuotient (G : Digraph V) (hwf : WellFounded (flip G.Adj)) : Type _ :=
  Multiplicative (G.misereAddCon hwf).Quotient

/-- Commutative monoid structure on `G.MisereQuotient hwf`. -/
instance instCommMonoidMisereQuotient (G : Digraph V) (hwf : WellFounded (flip G.Adj)) :
    CommMonoid (G.MisereQuotient hwf) :=
  inferInstanceAs (CommMonoid (Multiplicative (G.misereAddCon hwf).Quotient))

/-- Canonical surjective monoid homomorphism $\Phi : \mathrm{Multiplicative}(\mathrm{Multiset}\,V)
\to \mathcal{Q}(G)$ onto the Plambeck–Siegel misère quotient. -/
def toMisereQuotient (G : Digraph V) (hwf : WellFounded (flip G.Adj)) :
    Multiplicative (Multiset V) →* G.MisereQuotient hwf :=
  AddMonoidHom.toMultiplicative (G.misereAddCon hwf).mk'

/-- Image of a single position `v : V` in `G.MisereQuotient hwf`. -/
def posToMisereQuotient (G : Digraph V) (hwf : WellFounded (flip G.Adj)) (v : V) :
    G.MisereQuotient hwf := G.toMisereQuotient hwf (Multiplicative.ofAdd {v})

/-- `toMisereQuotient` maps `Multiplicative.ofAdd {v}` to `posToMisereQuotient v`. -/
@[simp] theorem toMisereQuotient_ofAdd_singleton (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (v : V) : G.toMisereQuotient hwf (Multiplicative.ofAdd {v}) = G.posToMisereQuotient hwf v := rfl

/-- `Digraph.toMisereQuotient` is surjective. -/
theorem toMisereQuotient_surjective (G : Digraph V) (hwf : WellFounded (flip G.Adj)) :
    Function.Surjective (G.toMisereQuotient hwf) := by
  intro q
  obtain ⟨M, hM⟩ := AddCon.mk'_surjective (c := G.misereAddCon hwf) (Multiplicative.toAdd q)
  refine ⟨Multiplicative.ofAdd M, ?_⟩
  change Multiplicative.ofAdd ((G.misereAddCon hwf).mk' M) = q
  rw [hM]; rfl

/-- Two multisets map to the same element of `G.MisereQuotient hwf` if and only if they are
misère-equivalent. -/
theorem toMisereQuotient_ofAdd_eq_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {M₁ M₂ : Multiset V} :
    G.toMisereQuotient hwf (Multiplicative.ofAdd M₁) =
      G.toMisereQuotient hwf (Multiplicative.ofAdd M₂) ↔ G.misereEquiv hwf M₁ M₂ := by
  change Multiplicative.ofAdd ((M₁ : (G.misereAddCon hwf).Quotient)) =
    Multiplicative.ofAdd ((M₂ : (G.misereAddCon hwf).Quotient)) ↔ _
  rw [EmbeddingLike.apply_eq_iff_eq, AddCon.eq, misereAddCon_rel]

/-- Every sink `v` of `G` maps to the identity `1` in `G.MisereQuotient hwf`. -/
@[simp] theorem posToMisereQuotient_eq_one_of_isSink {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {v : V} (hv : G.IsSink v) :
    G.posToMisereQuotient hwf v = 1 := by
  have h1 : (1 : G.MisereQuotient hwf) = G.toMisereQuotient hwf (Multiplicative.ofAdd 0) := rfl
  rw [← toMisereQuotient_ofAdd_singleton, h1, toMisereQuotient_ofAdd_eq_iff, misereEquiv_iff]
  let hwfM := multisetSum_wellFounded_flip hwf
  intro Z
  rw [Multiset.zero_add]
  induction Z using hwfM.induction with
  | h Z ih =>
    rw [isMiserePPosition_iff, isMiserePPosition_iff]
    have hsink : G.multisetSum.IsSink ({v} + Z) ↔ G.multisetSum.IsSink Z := by
      simp only [multisetSum_isSink_iff, Multiset.mem_add, Multiset.mem_singleton]
      exact ⟨fun h u hu ↦ h u (.inr hu),
        fun h u hu ↦ hu.elim (fun huv ↦ huv ▸ hv) (fun huZ ↦ h u huZ)⟩
    rw [hsink]
    refine and_congr_right' ⟨fun hall Z' hZZ' ↦
        (ih Z' hZZ').not.mp (hall ({v} + Z') (multisetSum_adj_add_right {v} hZZ')),
      fun hall N hN ↦ ?_⟩
    rcases multisetSum_adj_add_iff.mp hN with ⟨M₁', h1, rfl⟩ | ⟨Z', h2, rfl⟩
    · obtain ⟨w, hvw, _⟩ := multisetSum_adj_singleton_iff.mp h1; exact (hv w hvw).elim
    · exact (ih Z' h2).not.mpr (hall Z' h2)

/-- The **P-portion** (losing subset) $\mathcal{P}(G) \subseteq \mathcal{Q}(G)$ of the
Plambeck–Siegel misère quotient, consisting of classes of misère P-positions in `G.multisetSum`. -/
def misereLossSet (G : Digraph V) (hwf : WellFounded (flip G.Adj)) : Set (G.MisereQuotient hwf) :=
  {x | AddCon.liftOn (Multiplicative.toAdd x)
    (G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf))
    (by intro M₁ M₂ h; exact propext (by simpa using h 0))}

/-- The class of `M : Multiset V` in `G.MisereQuotient hwf` belongs to `G.misereLossSet hwf` if and
only if `M` is a misère P-position in `G.multisetSum`. -/
@[simp, grind =] theorem toMisereQuotient_mem_misereLossSet_iff {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {M : Multiset V} :
    G.toMisereQuotient hwf (Multiplicative.ofAdd M) ∈ G.misereLossSet hwf ↔
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) M := .rfl

/-- `G.posToMisereQuotient hwf v` belongs to `G.misereLossSet hwf` if and only if `v` is a misère
P-position in `G`. -/
@[simp, grind =] theorem posToMisereQuotient_mem_misereLossSet_iff {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {v : V} :
    G.posToMisereQuotient hwf v ∈ G.misereLossSet hwf ↔ G.IsMiserePPosition hwf v := by
  rw [← toMisereQuotient_ofAdd_singleton, toMisereQuotient_mem_misereLossSet_iff,
    multisetSum_isMiserePPosition_singleton_iff]

/-- The identity `1` of `G.MisereQuotient hwf` never lies in `G.misereLossSet hwf`. -/
@[simp] theorem one_notMem_misereLossSet {G : Digraph V} {hwf : WellFounded (flip G.Adj)} :
    (1 : G.MisereQuotient hwf) ∉ G.misereLossSet hwf :=
  not_isMiserePPosition_of_isSink (hwf := multisetSum_wellFounded_flip hwf) multisetSum_isSink_zero

/-- **Separability (Faithfulness) of the Misère Quotient.** Two elements `x, y` of
`G.MisereQuotient hwf` are equal if and only if `x * z` and `y * z` have identical membership in
`G.misereLossSet hwf` for every `z : G.MisereQuotient hwf`. -/
theorem misereQuotient_eq_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {x y : G.MisereQuotient hwf} :
    x = y ↔
      ∀ z : G.MisereQuotient hwf,
        (x * z ∈ G.misereLossSet hwf ↔ y * z ∈ G.misereLossSet hwf) := by
  refine ⟨fun h _ ↦ h ▸ .rfl, fun h ↦ ?_⟩
  obtain ⟨m₁, rfl⟩ := toMisereQuotient_surjective G hwf x
  obtain ⟨m₂, rfl⟩ := toMisereQuotient_surjective G hwf y
  induction m₁ with | ofAdd M₁ => ?_
  induction m₂ with | ofAdd M₂ => ?_
  rw [toMisereQuotient_ofAdd_eq_iff, misereEquiv_iff]
  intro Z
  simpa only [← map_mul, ← ofAdd_add, toMisereQuotient_mem_misereLossSet_iff] using
    h (G.toMisereQuotient hwf (Multiplicative.ofAdd Z))

private lemma misereEquiv_iff_apply_eq_of_reduced (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    {Q : Type*} [CommMonoid Q] {P : Set Q} (φ : Multiplicative (Multiset V) →* Q)
    (hsurj : Function.Surjective φ)
    (hsep : ∀ q₁ q₂ : Q, (∀ r : Q, q₁ * r ∈ P ↔ q₂ * r ∈ P) → q₁ = q₂)
    (hp : ∀ M : Multiset V,
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) M ↔
        φ (Multiplicative.ofAdd M) ∈ P) (M₁ M₂ : Multiset V) :
    G.misereEquiv hwf M₁ M₂ ↔ φ (Multiplicative.ofAdd M₁) = φ (Multiplicative.ofAdd M₂) := by
  constructor
  · intro heq
    refine hsep _ _ fun r ↦ ?_
    obtain ⟨z, rfl⟩ := hsurj r
    induction z with | ofAdd Z => ?_
    have h₁ := hp (M₁ + Z); have h₂ := hp (M₂ + Z)
    rw [ofAdd_add, map_mul] at h₁ h₂
    exact h₁.symm.trans ((heq Z).trans h₂)
  · intro hφ Z
    rw [hp (M₁ + Z), hp (M₂ + Z), ofAdd_add, ofAdd_add, map_mul, map_mul, hφ]

/-- **Universal Reduced Bipartite Monoid Isomorphism.** Any commutative monoid `Q` equipped with a
subset `P : Set Q` and a surjective monoid homomorphism `φ : Multiplicative (Multiset V) →* Q` that
is `P`-separable and pulls `P` back to the misère P-positions of `G.multisetSum` is canonically
isomorphic via `≃*` to `G.MisereQuotient hwf`. -/
noncomputable def MisereQuotient.mulEquivOfReduced (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    {Q : Type*} [CommMonoid Q] {P : Set Q} (φ : Multiplicative (Multiset V) →* Q)
    (hsurj : Function.Surjective φ)
    (hsep : ∀ q₁ q₂ : Q, (∀ r : Q, q₁ * r ∈ P ↔ q₂ * r ∈ P) → q₁ = q₂)
    (hp : ∀ M : Multiset V,
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) M ↔
        φ (Multiplicative.ofAdd M) ∈ P) : G.MisereQuotient hwf ≃* Q :=
  MulEquiv.ofBijective
    (AddMonoidHom.toMultiplicativeLeft
      ((G.misereAddCon hwf).lift (MonoidHom.toAdditiveRight φ) (by
        intro M₁ M₂ h
        rw [AddCon.ker_rel]
        change Additive.ofMul (φ (Multiplicative.ofAdd M₁)) =
          Additive.ofMul (φ (Multiplicative.ofAdd M₂))
        rw [EmbeddingLike.apply_eq_iff_eq]
        exact (misereEquiv_iff_apply_eq_of_reduced G hwf φ hsurj hsep hp M₁ M₂).mp h)))
    (by
      refine ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩
      · obtain ⟨m₁, rfl⟩ := toMisereQuotient_surjective G hwf x
        obtain ⟨m₂, rfl⟩ := toMisereQuotient_surjective G hwf y
        induction m₁ with | ofAdd M₁ => ?_
        induction m₂ with | ofAdd M₂ => ?_
        change φ (Multiplicative.ofAdd M₁) = φ (Multiplicative.ofAdd M₂) at hxy
        exact toMisereQuotient_ofAdd_eq_iff.mpr
          ((misereEquiv_iff_apply_eq_of_reduced G hwf φ hsurj hsep hp M₁ M₂).mpr hxy)
      · obtain ⟨m, rfl⟩ := hsurj q
        exact ⟨G.toMisereQuotient hwf m, rfl⟩)

/-- `MisereQuotient.mulEquivOfReduced` intertwines `G.toMisereQuotient hwf` with `φ`. -/
@[simp] theorem MisereQuotient.mulEquivOfReduced_toMisereQuotient (G : Digraph V)
    (hwf : WellFounded (flip G.Adj)) {Q : Type*} [CommMonoid Q] {P : Set Q}
    (φ : Multiplicative (Multiset V) →* Q) (hsurj : Function.Surjective φ)
    (hsep : ∀ q₁ q₂ : Q, (∀ r : Q, q₁ * r ∈ P ↔ q₂ * r ∈ P) → q₁ = q₂)
    (hp : ∀ M : Multiset V,
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) M ↔
        φ (Multiplicative.ofAdd M) ∈ P) (x : Multiplicative (Multiset V)) :
    MisereQuotient.mulEquivOfReduced G hwf φ hsurj hsep hp (G.toMisereQuotient hwf x) = φ x := rfl

/-- `MisereQuotient.mulEquivOfReduced` identifies `G.misereLossSet hwf` elementwise with `P`. -/
theorem MisereQuotient.mem_misereLossSet_iff_mulEquivOfReduced (G : Digraph V)
    (hwf : WellFounded (flip G.Adj)) {Q : Type*} [CommMonoid Q] {P : Set Q}
    (φ : Multiplicative (Multiset V) →* Q) (hsurj : Function.Surjective φ)
    (hsep : ∀ q₁ q₂ : Q, (∀ r : Q, q₁ * r ∈ P ↔ q₂ * r ∈ P) → q₁ = q₂)
    (hp : ∀ M : Multiset V,
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) M ↔
        φ (Multiplicative.ofAdd M) ∈ P) (x : G.MisereQuotient hwf) :
    x ∈ G.misereLossSet hwf ↔ MisereQuotient.mulEquivOfReduced G hwf φ hsurj hsep hp x ∈ P := by
  obtain ⟨m, rfl⟩ := toMisereQuotient_surjective G hwf x
  induction m with | ofAdd M => ?_
  simpa only [toMisereQuotient_mem_misereLossSet_iff,
    MisereQuotient.mulEquivOfReduced_toMisereQuotient] using hp M

/-- The image of `G.misereLossSet hwf` under `MisereQuotient.mulEquivOfReduced` equals `P`. -/
theorem MisereQuotient.image_mulEquivOfReduced_misereLossSet (G : Digraph V)
    (hwf : WellFounded (flip G.Adj)) {Q : Type*} [CommMonoid Q] {P : Set Q}
    (φ : Multiplicative (Multiset V) →* Q) (hsurj : Function.Surjective φ)
    (hsep : ∀ q₁ q₂ : Q, (∀ r : Q, q₁ * r ∈ P ↔ q₂ * r ∈ P) → q₁ = q₂)
    (hp : ∀ M : Multiset V,
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) M ↔
        φ (Multiplicative.ofAdd M) ∈ P) :
    Set.image (MisereQuotient.mulEquivOfReduced G hwf φ hsurj hsep hp)
      (G.misereLossSet hwf) = P := by
  let e := MisereQuotient.mulEquivOfReduced G hwf φ hsurj hsep hp
  ext q
  refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸
      (MisereQuotient.mem_misereLossSet_iff_mulEquivOfReduced G hwf φ hsurj hsep hp x).mp hx,
    fun hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩⟩
  rwa [MisereQuotient.mem_misereLossSet_iff_mulEquivOfReduced G hwf φ hsurj hsep hp,
    e.apply_symm_apply]

/-- Uniqueness of `MisereQuotient.mulEquivOfReduced` among multiplicative equivalences intertwining
`G.toMisereQuotient hwf` and `φ`. -/
theorem MisereQuotient.mulEquivOfReduced_unique (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    {Q : Type*} [CommMonoid Q] {P : Set Q} (φ : Multiplicative (Multiset V) →* Q)
    (hsurj : Function.Surjective φ)
    (hsep : ∀ q₁ q₂ : Q, (∀ r : Q, q₁ * r ∈ P ↔ q₂ * r ∈ P) → q₁ = q₂)
    (hp : ∀ M : Multiset V,
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) M ↔
        φ (Multiplicative.ofAdd M) ∈ P) (e' : G.MisereQuotient hwf ≃* Q)
    (he' : ∀ x : Multiplicative (Multiset V), e' (G.toMisereQuotient hwf x) = φ x) :
    e' = MisereQuotient.mulEquivOfReduced G hwf φ hsurj hsep hp := by
  ext y
  obtain ⟨x, rfl⟩ := toMisereQuotient_surjective G hwf y
  rw [he', MisereQuotient.mulEquivOfReduced_toMisereQuotient]
end MultisetSumAndQuotient

/-! ### 3. Misère-Tame Games, Bouton's Formula, and Plambeck Quotient Finiteness -/

section MisereTame
variable {V : Type*}

/-- A well-founded out-locally finite game digraph `G` is **misère-tame** if every non-sink
position of Grundy value `0` admits an option of Grundy value `1`. -/
def IsMisereTame (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : Prop :=
  ∀ ⦃s : V⦄, ¬ G.IsSink s → G.grundy hwf hfin s = 0 → ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1

/-- Definitional unfolding of `Digraph.IsMisereTame`. -/
lemma isMisereTame_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) :
    G.IsMisereTame hwf hfin =
      ∀ ⦃s : V⦄, ¬ G.IsSink s → G.grundy hwf hfin s = 0 →
        ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1 := rfl

/-- Characterization of `Digraph.IsMisereTame`. -/
@[simp, grind =] theorem isMisereTame_iff {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} :
    G.IsMisereTame hwf hfin ↔
      ∀ ⦃s : V⦄, ¬ G.IsSink s → G.grundy hwf hfin s = 0 →
        ∃ t : V, G.Adj s t ∧ G.grundy hwf hfin t = 1 := .rfl

/-- The canonical Nim-heap digraph `Digraph.nimHeap` on `ℕ` is misère-tame. -/
theorem nimHeap_isMisereTame :
    nimHeap.IsMisereTame nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite := by
  intro n hns hg0
  rw [grundy_nimHeap] at hg0; subst hg0
  exact (hns fun m hm ↦ Nat.not_lt_zero m hm).elim

/-- Forward-closed induced subdigraphs preserve `Digraph.IsMisereTame`. -/
theorem Induce.isMisereTame {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (htame : G.IsMisereTame hwf hfin) {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (hfinS : (G.induce S).IsOutLocallyFinite) :
    (G.induce S).IsMisereTame hwfS hfinS := by
  intro x hns hg0
  rw [Induce.isSink_iff hS x] at hns
  rw [Induce.grundy_eq hwf hfin hS hwfS hfinS x] at hg0
  obtain ⟨t, hxt, hgt⟩ := htame hns hg0
  exact ⟨⟨t, hS x.property hxt⟩, induce_adj.mpr hxt,
    (Induce.grundy_eq hwf hfin hS hwfS hfinS ⟨t, hS x.property hxt⟩).trans hgt⟩

/-- The bitwise exclusive-or (Nim-sum) of the component Grundy values of `M : Multiset V`, defined
via `Multiset.fold` on `M.map (G.grundy hwf hfin)`. -/
noncomputable def multisetGrundyXor (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (M : Multiset V) : ℕ :=
  (M.map (G.grundy hwf hfin)).fold (· ^^^ · : ℕ → ℕ → ℕ) 0

/-- Definitional unfolding of `Digraph.multisetGrundyXor`. -/
lemma multisetGrundyXor_def (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (M : Multiset V) :
    G.multisetGrundyXor hwf hfin M = (M.map (G.grundy hwf hfin)).fold (· ^^^ · : ℕ → ℕ → ℕ) 0 := rfl

/-- The Grundy XOR of `0 : Multiset V` is `0`. -/
@[simp, grind =] theorem multisetGrundyXor_zero (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) : G.multisetGrundyXor hwf hfin 0 = 0 := rfl

/-- Prepending `u` via `::ₘ` XORs `G.grundy hwf hfin u` into `G.multisetGrundyXor`. -/
@[simp, grind =] theorem multisetGrundyXor_cons (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (u : V) (M : Multiset V) :
    G.multisetGrundyXor hwf hfin (u ::ₘ M) =
      G.grundy hwf hfin u ^^^ G.multisetGrundyXor hwf hfin M := by simp [multisetGrundyXor]

/-- The Grundy XOR of `{u}` equals `G.grundy hwf hfin u`. -/
@[simp, grind =] theorem multisetGrundyXor_singleton (G : Digraph V)
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (u : V) :
    G.multisetGrundyXor hwf hfin {u} = G.grundy hwf hfin u := by
  rw [← Multiset.cons_zero u, multisetGrundyXor_cons, multisetGrundyXor_zero, Nat.xor_zero]

/-- `Digraph.multisetGrundyXor` converts multiset addition into bitwise XOR. -/
@[simp, grind =] theorem multisetGrundyXor_add (G : Digraph V) (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) (M₁ M₂ : Multiset V) :
    G.multisetGrundyXor hwf hfin (M₁ + M₂) =
      G.multisetGrundyXor hwf hfin M₁ ^^^ G.multisetGrundyXor hwf hfin M₂ := by
  rw [multisetGrundyXor, Multiset.map_add, ← Nat.zero_xor 0, Multiset.fold_add]; rfl

/-- `Digraph.multisetGrundyXor` on `tupleToMultiset r` agrees with the list XOR fold over `Fin k`.
-/
@[simp, grind =] theorem multisetGrundyXor_tupleToMultiset {k : ℕ} (G : Digraph V)
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (r : Fin k → V) :
    G.multisetGrundyXor hwf hfin (tupleToMultiset r) =
      (List.ofFn fun i : Fin k ↦ G.grundy hwf hfin (r i)).foldr (· ^^^ ·) 0 := by
  simp [multisetGrundyXor, tupleToMultiset, List.map_ofFn, Function.comp_def]

/-- **Sprague–Grundy Theorem for Multiset Sums.** On any well-founded out-locally finite game
digraph `G`, `G.multisetSum.grundy` equals `G.multisetGrundyXor`. -/
@[simp, grind =]
theorem grundy_multisetSum {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {hwfM : WellFounded (flip G.multisetSum.Adj)}
    {hfinM : G.multisetSum.IsOutLocallyFinite} (M : Multiset V) :
    G.multisetSum.grundy hwfM hfinM M = G.multisetGrundyXor hwf hfin M := by
  have haux : ∀ (N : Multiset V) {c : ℕ}, c < G.multisetGrundyXor hwf hfin N →
      ∃ N' : Multiset V, G.multisetSum.Adj N N' ∧ G.multisetGrundyXor hwf hfin N' = c := by
    intro N
    induction N using Multiset.induction_on with
    | empty => exact fun hc ↦ (Nat.not_lt_zero _ hc).elim
    | cons u C ihC =>
      intro c hc
      rw [multisetGrundyXor_cons] at hc
      rcases Nat.lt_xor_cases hc with hcu | hcC
      · obtain ⟨v, huv, hgv⟩ := exists_adj_grundy_eq hcu
        exact ⟨v ::ₘ C, ⟨u, v, C, rfl, huv, rfl⟩,
          by rw [multisetGrundyXor_cons, hgv, Nat.xor_xor_cancel_right]⟩
      · obtain ⟨C', hCC', hgC'⟩ := ihC hcC
        exact ⟨u ::ₘ C',
          by simpa only [Multiset.singleton_add] using multisetSum_adj_add_right {u} hCC',
          by rw [multisetGrundyXor_cons, hgC', Nat.xor_comm c, Nat.xor_xor_cancel_left]⟩
  induction M using hwfM.induction with
  | h M ih =>
    refine grundy_eq_iff.mpr ⟨fun M' hadj ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih M' hadj]
      rcases hadj with ⟨u, v, C, rfl, huv, rfl⟩
      rw [multisetGrundyXor_cons, multisetGrundyXor_cons]
      exact fun hxor ↦ grundy_ne_of_adj huv
        (by simpa only [Nat.xor_xor_cancel_right] using
          congrArg (· ^^^ G.multisetGrundyXor hwf hfin C) hxor)
    · obtain ⟨M', hadj, hgM'⟩ := haux M hb
      exact ⟨M', hadj, (ih M' hadj).trans hgM'⟩

private def tupleXor {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  (List.ofFn a).foldr (· ^^^ ·) 0

private lemma tupleXor_zero (a : Fin 0 → ℕ) : tupleXor a = 0 := rfl

private lemma tupleXor_succ {k : ℕ} (a : Fin (k + 1) → ℕ) :
    tupleXor a = a 0 ^^^ tupleXor (fun i : Fin k ↦ a i.succ) := by
  unfold tupleXor; rw [List.ofFn_succ, List.foldr_cons]

private lemma tupleXor_eq_zero_of_forall_eq_zero {k : ℕ} {a : Fin k → ℕ} (h : ∀ i, a i = 0) :
    tupleXor a = 0 := by
  induction k with
  | zero => exact tupleXor_zero a
  | succ k ih => rw [tupleXor_succ, h 0, ih fun i ↦ h i.succ, Nat.zero_xor]

private lemma tupleXor_lt_two_of_forall_le_one {k : ℕ} {a : Fin k → ℕ} (h : ∀ i, a i ≤ 1) :
    tupleXor a < 2 := by
  induction k with
  | zero => rw [tupleXor_zero]; decide
  | succ k ih =>
    rw [tupleXor_succ]
    have h0 : a 0 < 2 ^ 1 := by have := h 0; omega
    exact Nat.xor_lt_two_pow h0 (ih fun i ↦ h i.succ)

private lemma tupleXor_update {k : ℕ} (a : Fin k → ℕ) (i : Fin k) (v : ℕ) :
    tupleXor (Function.update a i v) = tupleXor a ^^^ a i ^^^ v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ ?_ i
    · rw [tupleXor_succ, tupleXor_succ, Function.update_self]
      have htail : (fun j : Fin k ↦ Function.update a 0 v j.succ) = fun j : Fin k ↦ a j.succ :=
        funext fun j ↦ Function.update_of_ne (Fin.succ_ne_zero j) v a
      rw [htail, Nat.xor_comm (a 0), Nat.xor_xor_cancel_right, Nat.xor_comm]
    · intro j
      rw [tupleXor_succ, tupleXor_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have htail : (fun m : Fin k ↦ Function.update a j.succ v m.succ) =
          Function.update (fun m : Fin k ↦ a m.succ) j v := by
        ext m
        rcases eq_or_ne m j with rfl | hmj
        · simp
        · simp [Function.update_of_ne hmj, Function.update_of_ne (Fin.succ_inj.ne.mpr hmj)]
      rw [htail, ih (fun m : Fin k ↦ a m.succ) j, Nat.xor_assoc (a 0), Nat.xor_assoc (a 0),
        Nat.xor_assoc]

private lemma tupleXor_ne_zero_of_two_le_of_forall_ne_le_one {k : ℕ} {a : Fin k → ℕ} {i : Fin k}
    (hi : 2 ≤ a i) (hother : ∀ j : Fin k, j ≠ i → a j ≤ 1) :
    tupleXor a ≠ 0 := by
  let b : Fin k → ℕ := Function.update a i 0
  have hb_lt : tupleXor b < 2 := tupleXor_lt_two_of_forall_le_one fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · simp [b]
    · simpa [b, Function.update_of_ne hji] using hother j hji
  have hrel : tupleXor b = tupleXor a ^^^ a i := by simpa [b] using tupleXor_update a i 0
  intro h0; rw [h0, Nat.zero_xor] at hrel; omega

private lemma update_grundy_le_one_and_xor {k : ℕ} {W : Fin k → Type*}
    {D : ∀ i : Fin k, Digraph (W i)} {hwf : ∀ i, WellFounded (flip (D i).Adj)}
    {hfin : ∀ i, (D i).IsOutLocallyFinite} {s : ∀ i, W i} {i : Fin k} {ti : W i} {m : ℕ}
    (hm : m ≤ 1) (hgt : (D i).grundy (hwf i) (hfin i) ti = m)
    (hother : ∀ j : Fin k, j ≠ i → (D j).grundy (hwf j) (hfin j) (s j) ≤ 1) :
    (∀ j : Fin k, (D j).grundy (hwf j) (hfin j) (Function.update s i ti j) ≤ 1) ∧
      tupleXor (fun j ↦ (D j).grundy (hwf j) (hfin j) (Function.update s i ti j)) =
        tupleXor (fun j ↦ (D j).grundy (hwf j) (hfin j) (s j)) ^^^
          (D i).grundy (hwf i) (hfin i) (s i) ^^^ m := by
  have hfun : (fun j : Fin k ↦ (D j).grundy (hwf j) (hfin j) (Function.update s i ti j)) =
      Function.update (fun j ↦ (D j).grundy (hwf j) (hfin j) (s j)) i m := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simpa using hgt
    · simp [Function.update_of_ne hji]
  refine ⟨fun j ↦ ?_, by rw [hfun, tupleXor_update]⟩
  have hj := congrFun hfun j
  rw [hj]
  rcases eq_or_ne j i with rfl | hji
  · simpa using hm
  · simpa [Function.update_of_ne hji] using hother j hji

/-- **Bouton's Tame Misère Theorem on Indexed Disjunctive Sums.** Given a `Fin k`-indexed family of
well-founded out-locally finite game digraphs `D` each satisfying `IsMisereTame`, `r` is a misère
P-position in `piCartesianSum D` if and only if the bitwise XOR of the component Grundy values
equals `1` when all component Grundy values are `≤ 1`, and equals `0` otherwise. -/
theorem piCartesianSum_isMiserePPosition_iff_of_isMisereTame {k : ℕ} {W : Fin k → Type*}
    {D : ∀ i : Fin k, Digraph (W i)}
    {hwf : ∀ i : Fin k, WellFounded (flip (D i).Adj)}
    {hfin : ∀ i : Fin k, (D i).IsOutLocallyFinite}
    (htame : ∀ i : Fin k, (D i).IsMisereTame (hwf i) (hfin i))
    (hwfPi : WellFounded (flip (piCartesianSum D).Adj)) (r : ∀ i : Fin k, W i) :
    (piCartesianSum D).IsMiserePPosition hwfPi r ↔
      (if ∀ i : Fin k, (D i).grundy (hwf i) (hfin i) (r i) ≤ 1 then
        (List.ofFn fun i : Fin k ↦ (D i).grundy (hwf i) (hfin i) (r i)).foldr (· ^^^ ·) 0 = 1
      else
        (List.ofFn fun i : Fin k ↦ (D i).grundy (hwf i) (hfin i) (r i)).foldr (· ^^^ ·) 0 = 0) := by
  let g : ∀ i : Fin k, W i → ℕ := fun i x ↦ (D i).grundy (hwf i) (hfin i) x
  let hfinPi := piCartesianSum_isOutLocallyFinite_fin hfin
  let K : (∀ i : Fin k, W i) → Prop := fun x ↦
    if ∀ i : Fin k, g i (x i) ≤ 1 then tupleXor (fun i ↦ g i (x i)) = 1
    else tupleXor (fun i ↦ g i (x i)) = 0
  refine isMiserePPosition_iff_of_kernel hwfPi (K := K) ?_ ?_ ?_ r
  · intro s hs
    have hall0 : ∀ i : Fin k, g i (s i) = 0 := fun i ↦
      grundy_eq_zero_of_isSink fun t hit ↦ hs (Function.update s i t)
        ⟨i, by simpa using hit, fun j hj ↦ Function.update_of_ne hj t s⟩
    have hall1 : ∀ i : Fin k, g i (s i) ≤ 1 := fun i ↦ by rw [hall0 i]; decide
    simp only [K, ite_eq_left hall1, tupleXor_eq_zero_of_forall_eq_zero hall0]; decide
  · intro s t hKs hst
    have hne : tupleXor (fun i ↦ g i (t i)) ≠ tupleXor (fun i ↦ g i (s i)) := by
      simpa only [tupleXor, g, ← piCartesianSum_grundy_fin hwf hfin hwfPi hfinPi] using
        grundy_ne_of_adj (hwf := hwfPi) (hfin := hfinPi) hst
    obtain ⟨i, _, hrest⟩ := hst
    by_cases hs1 : ∀ j : Fin k, g j (s j) ≤ 1
    · have hxs : tupleXor (fun j ↦ g j (s j)) = 1 := by simpa only [K, ite_eq_left hs1] using hKs
      by_cases ht1 : ∀ j : Fin k, g j (t j) ≤ 1
      · simp only [K, ite_eq_left ht1]; omega
      · simp only [K, ite_eq_right ht1]
        have hti : 2 ≤ g i (t i) := by
          by_contra hlt; refine ht1 fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hji
          · omega
          · rw [hrest j hji]; exact hs1 j
        exact tupleXor_ne_zero_of_two_le_of_forall_ne_le_one hti fun j hj ↦
          hrest j hj ▸ hs1 j
    · have hxs : tupleXor (fun j ↦ g j (s j)) = 0 := by simpa only [K, ite_eq_right hs1] using hKs
      by_cases ht1 : ∀ j : Fin k, g j (t j) ≤ 1
      · exfalso
        have hsi : 2 ≤ g i (s i) := by
          by_contra hlt; refine hs1 fun j ↦ ?_
          rcases eq_or_ne j i with rfl | hji
          · omega
          · rw [← hrest j hji]; exact ht1 j
        exact tupleXor_ne_zero_of_two_le_of_forall_ne_le_one hsi
          (fun j hj ↦ hrest j hj ▸ ht1 j) hxs
      · simp only [K, ite_eq_right ht1]; omega
  · intro s hns hnK
    by_cases hs1 : ∀ j : Fin k, g j (s j) ≤ 1
    · have hne1 : tupleXor (fun j ↦ g j (s j)) ≠ 1 := by simpa only [K, ite_eq_left hs1] using hnK
      have hx0 : tupleXor (fun j ↦ g j (s j)) = 0 := by
        have := tupleXor_lt_two_of_forall_le_one hs1; omega
      by_cases hex1 : ∃ i : Fin k, g i (s i) = 1
      · obtain ⟨i, hgi1⟩ := hex1
        obtain ⟨ti, hsti, hgti⟩ := exists_adj_grundy_eq (by omega : 0 < g i (s i))
        obtain ⟨ht1, htx⟩ := update_grundy_le_one_and_xor (Nat.zero_le 1) hgti fun j _ ↦ hs1 j
        refine ⟨Function.update s i ti,
          ⟨i, by simpa using hsti, fun j hj ↦ Function.update_of_ne hj ti s⟩, ?_⟩
        simp only [K, g, ite_eq_left ht1]; rw [htx]; change tupleXor (fun j ↦ g j (s j)) ^^^
          g i (s i) ^^^ 0 = 1; rw [hx0, hgi1]; decide
      · have hall0 : ∀ j : Fin k, g j (s j) = 0 := fun j ↦ by
          have := hs1 j; have : g j (s j) ≠ 1 := fun h ↦ hex1 ⟨j, h⟩; omega
        have hex_move : ∃ i : Fin k, ¬ (D i).IsSink (s i) := by
          by_contra hall_sink; push Not at hall_sink
          exact hns fun t ⟨i, hsti, _⟩ ↦ hall_sink i (t i) hsti
        obtain ⟨i, hnsi⟩ := hex_move
        obtain ⟨ti, hsti, hgti⟩ := htame i hnsi (hall0 i)
        obtain ⟨ht1, htx⟩ := update_grundy_le_one_and_xor (le_refl 1) hgti fun j _ ↦ hs1 j
        refine ⟨Function.update s i ti,
          ⟨i, by simpa using hsti, fun j hj ↦ Function.update_of_ne hj ti s⟩, ?_⟩
        simp only [K, g, ite_eq_left ht1]; rw [htx]; change tupleXor (fun j ↦ g j (s j)) ^^^
          g i (s i) ^^^ 1 = 1; rw [hx0, hall0 i]; decide
    · have hne0 : tupleXor (fun j ↦ g j (s j)) ≠ 0 := by simpa only [K, ite_eq_right hs1] using hnK
      have hex2 : ∃ i : Fin k, 2 ≤ g i (s i) := by
        by_contra hall; push Not at hall
        exact hs1 fun j ↦ Nat.lt_succ_iff.mp (hall j)
      obtain ⟨i, hgi2⟩ := hex2
      by_cases hother : ∀ j : Fin k, j ≠ i → g j (s j) ≤ 1
      · let b : Fin k → ℕ := Function.update (fun j ↦ g j (s j)) i 0
        have hb_lt : tupleXor b < 2 := tupleXor_lt_two_of_forall_le_one fun j ↦ by
          rcases eq_or_ne j i with rfl | hji
          · simp [b]
          · simpa [b, Function.update_of_ne hji] using hother j hji
        let target : ℕ := 1 ^^^ tupleXor b
        have htarget_lt2 : target < 2 := Nat.xor_lt_two_pow (n := 1) (by decide) hb_lt
        obtain ⟨ti, hsti, hgti⟩ := exists_adj_grundy_eq (lt_of_lt_of_le htarget_lt2 hgi2)
        obtain ⟨ht1, htx⟩ := update_grundy_le_one_and_xor (by omega : target ≤ 1) hgti hother
        refine ⟨Function.update s i ti,
          ⟨i, by simpa using hsti, fun j hj ↦ Function.update_of_ne hj ti s⟩, ?_⟩
        have hb_eq : tupleXor b = tupleXor (fun j ↦ g j (s j)) ^^^ g i (s i) := by
          simpa [b] using tupleXor_update (fun j ↦ g j (s j)) i 0
        simp only [K, g, ite_eq_left ht1]
        rw [htx]; change tupleXor (fun j ↦ g j (s j)) ^^^ g i (s i) ^^^ (1 ^^^ tupleXor b) = 1
        rw [← hb_eq, Nat.xor_comm 1, Nat.xor_xor_cancel_left]
      · push Not at hother
        obtain ⟨j₀, hj₀i, hgj₀⟩ := hother
        have hgPi_pos : 0 < (piCartesianSum D).grundy hwfPi hfinPi s := by
          rw [piCartesianSum_grundy_fin hwf hfin hwfPi hfinPi]; exact Nat.pos_of_ne_zero hne0
        obtain ⟨t, ⟨m, hstm, hrest⟩, hgt0⟩ := exists_adj_grundy_eq hgPi_pos
        rw [piCartesianSum_grundy_fin hwf hfin hwfPi hfinPi] at hgt0
        have hnt1 : ¬ ∀ j : Fin k, g j (t j) ≤ 1 := fun hallt ↦ by
          rcases eq_or_ne m i with rfl | hmi
          · have h1 := hallt j₀; rw [hrest j₀ hj₀i] at h1; omega
          · have h1 := hallt i; rw [hrest i hmi.symm] at h1; omega
        exact ⟨t, ⟨m, hstm, hrest⟩, by simpa only [K, ite_eq_right hnt1, tupleXor] using hgt0⟩

/-- **Bouton's Tame Misère Theorem on Multiset Disjunctive Sums.** For any misère-tame well-founded
out-locally finite game digraph `G`, `M : Multiset V` is a misère P-position in `G.multisetSum` if
and only if `G.multisetGrundyXor hwf hfin M = 1` when every `u ∈ M` has Grundy value `≤ 1`, and
`G.multisetGrundyXor hwf hfin M = 0` otherwise. -/
theorem multisetSum_isMiserePPosition_iff_of_isMisereTame {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite}
    (htame : G.IsMisereTame hwf hfin) (M : Multiset V) :
    G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) M ↔
      (if ∀ u ∈ M, G.grundy hwf hfin u ≤ 1 then
        G.multisetGrundyXor hwf hfin M = 1
      else
        G.multisetGrundyXor hwf hfin M = 0) := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep M
  change G.multisetSum.IsMiserePPosition _ (l : Multiset V) ↔
    (if ∀ u ∈ (l : Multiset V), G.grundy hwf hfin u ≤ 1 then
      G.multisetGrundyXor hwf hfin (l : Multiset V) = 1
    else
      G.multisetGrundyXor hwf hfin (l : Multiset V) = 0)
  let r : Fin l.length → V := fun i ↦ l[i]
  have htuple : tupleToMultiset r = (l : Multiset V) := by simp [tupleToMultiset, r]
  let hwfPi := piCartesianSum_wellFounded_flip_fin fun _ : Fin l.length ↦ hwf
  rw [← htuple, ← piCartesianSum_isMiserePPosition_iff_multisetSum hwf hwfPi r,
    piCartesianSum_isMiserePPosition_iff_of_isMisereTame (fun _ ↦ htame) hwfPi r,
    ← multisetGrundyXor_tupleToMultiset G hwf hfin r]
  have hcond : (∀ i : Fin l.length, G.grundy hwf hfin (r i) ≤ 1) ↔
      ∀ u ∈ tupleToMultiset r, G.grundy hwf hfin u ≤ 1 := by
    simp only [mem_tupleToMultiset_iff]
    exact ⟨fun h u ⟨i, hi⟩ ↦ hi ▸ h i, fun h i ↦ h (r i) ⟨i, rfl⟩⟩
  by_cases h1 : ∀ i : Fin l.length, G.grundy hwf hfin (r i) ≤ 1
  · rw [ite_eq_left h1, ite_eq_left (hcond.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (hcond.not.mp h1)]

/-- **Bouton's Classical Misère Nim Theorem (Indexed Form, 1901).** A `Fin k`-tuple `r : Fin k → ℕ`
of Nim heaps is a misère P-position in `piCartesianSum (fun _ : Fin k ↦ nimHeap)` if and only if
the bitwise XOR of the heap sizes equals `1` when all heaps have size `≤ 1`, and equals `0`
otherwise. -/
theorem nimHeap_piCartesianSum_isMiserePPosition_iff {k : ℕ}
    (hwfPi : WellFounded (flip (piCartesianSum fun _ : Fin k ↦ nimHeap).Adj)) (r : Fin k → ℕ) :
    (piCartesianSum fun _ : Fin k ↦ nimHeap).IsMiserePPosition hwfPi r ↔
      (if ∀ i : Fin k, r i ≤ 1 then (List.ofFn r).foldr (· ^^^ ·) 0 = 1
      else (List.ofFn r).foldr (· ^^^ ·) 0 = 0) := by
  simpa only [grundy_nimHeap] using
    piCartesianSum_isMiserePPosition_iff_of_isMisereTame
      (fun _ : Fin k ↦ nimHeap_isMisereTame) hwfPi r

/-- **Bouton's Classical Misère Nim Theorem (Multiset Form, 1901).** A multiset `M : Multiset ℕ` of
Nim heaps is a misère P-position in `nimHeap.multisetSum` if and only if `M.fold (· ^^^ ·) 0 = 1`
when every heap in `M` has size `≤ 1`, and `M.fold (· ^^^ ·) 0 = 0` otherwise. -/
theorem nimHeap_multisetSum_isMiserePPosition_iff (M : Multiset ℕ) :
    nimHeap.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip nimHeap_wellFounded_flip)
        M ↔
      (if ∀ n ∈ M, n ≤ 1 then M.fold (· ^^^ · : ℕ → ℕ → ℕ) 0 = 1
      else M.fold (· ^^^ · : ℕ → ℕ → ℕ) 0 = 0) := by
  have h := multisetSum_isMiserePPosition_iff_of_isMisereTame nimHeap_isMisereTame M
  have hg : nimHeap.grundy nimHeap_wellFounded_flip nimHeap_isOutLocallyFinite = id :=
    funext grundy_nimHeap
  simpa only [multisetGrundyXor, hg, id_eq, Multiset.map_id'] using h

private lemma misereQuotient_quotient_bound {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {B k : ℕ} (htame : G.IsMisereTame hwf hfin)
    (hbdd : ∀ s : V, G.grundy hwf hfin s ≤ B) (hk : B < 2 ^ k) :
    Finite (G.MisereQuotient hwf) ∧ Nat.card (G.MisereQuotient hwf) ≤ 2 ^ k + 2 := by
  classical
  have hxor_lt : ∀ M : Multiset V, G.multisetGrundyXor hwf hfin M < 2 ^ k := fun M ↦
    Multiset.induction_on M (Nat.two_pow_pos k) fun u C ih ↦ by
      rw [multisetGrundyXor_cons]; exact Nat.xor_lt_two_pow (lt_of_le_of_lt (hbdd u) hk) ih
  have hxor_le_one : ∀ M : Multiset V, (¬ ∃ v ∈ M, 2 ≤ G.grundy hwf hfin v) →
      G.multisetGrundyXor hwf hfin M < 2 := fun M ↦
    Multiset.induction_on M (fun _ ↦ by simp) fun u C ih hno ↦ by
      rw [multisetGrundyXor_cons]
      have hu : G.grundy hwf hfin u < 2 ^ 1 := by
        by_contra hge; exact hno ⟨u, Multiset.mem_cons_self u C, by omega⟩
      exact Nat.xor_lt_two_pow hu
        (ih fun ⟨v, hv, hv2⟩ ↦ hno ⟨v, Multiset.mem_cons_of_mem hv, hv2⟩)
  let profile : Multiset V → Fin (2 ^ k) ⊕ Bool := fun M ↦
    if ∃ v ∈ M, 2 ≤ G.grundy hwf hfin v then
      Sum.inl ⟨G.multisetGrundyXor hwf hfin M, hxor_lt M⟩
    else Sum.inr (decide (G.multisetGrundyXor hwf hfin M = 1))
  have hprof : ∀ {M₁ M₂ : Multiset V}, profile M₁ = profile M₂ → G.misereEquiv hwf M₁ M₂ := by
    intro M₁ M₂ hp Z
    have ⟨hex, hxor⟩ :
        ((∃ v ∈ M₁, 2 ≤ G.grundy hwf hfin v) ↔ (∃ v ∈ M₂, 2 ≤ G.grundy hwf hfin v)) ∧
          G.multisetGrundyXor hwf hfin M₁ = G.multisetGrundyXor hwf hfin M₂ := by
      dsimp only [profile] at hp; split_ifs at hp with h₁ h₂ h₂
      · exact ⟨⟨fun _ ↦ h₂, fun _ ↦ h₁⟩, Fin.mk.inj (Sum.inl.inj hp)⟩
      · have hd := decide_eq_decide.mp (Sum.inr.inj hp)
        have := hxor_le_one M₁ h₁; have := hxor_le_one M₂ h₂
        exact ⟨⟨fun h ↦ (h₁ h).elim, fun h ↦ (h₂ h).elim⟩, by omega⟩
    rw [multisetSum_isMiserePPosition_iff_of_isMisereTame htame (M₁ + Z),
      multisetSum_isMiserePPosition_iff_of_isMisereTame htame (M₂ + Z),
      multisetGrundyXor_add, multisetGrundyXor_add, hxor]
    have hnot : ∀ M : Multiset V, (∀ u ∈ M + Z, G.grundy hwf hfin u ≤ 1) ↔
        ¬ ((∃ v ∈ M, 2 ≤ G.grundy hwf hfin v) ∨ (∃ v ∈ Z, 2 ≤ G.grundy hwf hfin v)) :=
      fun M ↦ ⟨fun hall h ↦ h.elim
          (fun ⟨v, hv, _⟩ ↦ by have := hall v (Multiset.mem_add.mpr (.inl hv)); omega)
          (fun ⟨v, hv, _⟩ ↦ by have := hall v (Multiset.mem_add.mpr (.inr hv)); omega),
        fun hne u hu ↦ by
          by_contra hgt; rcases Multiset.mem_add.mp hu with huM | huZ
          · exact hne (.inl ⟨u, huM, by omega⟩)
          · exact hne (.inr ⟨u, huZ, by omega⟩)⟩
    have hle : (∀ u ∈ M₁ + Z, G.grundy hwf hfin u ≤ 1) ↔
        (∀ u ∈ M₂ + Z, G.grundy hwf hfin u ≤ 1) := by rw [hnot M₁, hnot M₂, hex]
    by_cases h1 : ∀ u ∈ M₁ + Z, G.grundy hwf hfin u ≤ 1
    · rw [ite_eq_left h1, ite_eq_left (hle.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (hle.not.mp h1)]
  let s : Setoid (Multiset V) := Setoid.ker profile
  have : Finite (Quotient s) :=
    Finite.of_injective (Setoid.kerLift profile) (Setoid.kerLift_injective profile)
  let π : Quotient s → G.MisereQuotient hwf :=
    Quotient.lift (fun M ↦ G.toMisereQuotient hwf (Multiplicative.ofAdd M)) fun _ _ h ↦
      toMisereQuotient_ofAdd_eq_iff.mpr (hprof h)
  have hπ : Function.Surjective π := fun q ↦ by
    obtain ⟨m, rfl⟩ := toMisereQuotient_surjective G hwf q
    induction m with | ofAdd M => exact ⟨Quotient.mk s M, rfl⟩
  have hfinQ : Finite (G.MisereQuotient hwf) := Finite.of_surjective π hπ
  refine ⟨hfinQ, le_trans (Nat.card_le_card_of_surjective π hπ) ?_⟩
  refine le_trans
    (Nat.card_le_card_of_injective (Setoid.kerLift profile) (Setoid.kerLift_injective profile)) ?_
  simp [Nat.card_eq_fintype_card]

/-- **Plambeck's Bounded Tame Quotient Finiteness Theorem.** If `G` is a misère-tame well-founded
out-locally finite game digraph with uniformly bounded Grundy values, then `G.MisereQuotient hwf`
is finite. -/
theorem finite_misereQuotient_of_isMisereTame {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} (htame : G.IsMisereTame hwf hfin)
    (hbdd : ∃ B : ℕ, ∀ s : V, G.grundy hwf hfin s ≤ B) :
    Finite (G.MisereQuotient hwf) := by
  obtain ⟨B, hB⟩ := hbdd
  exact (misereQuotient_quotient_bound htame hB
    (lt_trans (Nat.lt_succ_self B) Nat.lt_two_pow_self)).1

/-- **Plambeck's Quantitative Bounded Tame Quotient Bound.** If `G` is a misère-tame well-founded
out-locally finite game digraph whose Grundy values satisfy `G.grundy hwf hfin s ≤ B` for all
`s : V` with `B < 2 ^ k`, then `Nat.card (G.MisereQuotient hwf) ≤ 2 ^ k + 2`. -/
theorem card_misereQuotient_le_of_isMisereTame {G : Digraph V} {hwf : WellFounded (flip G.Adj)}
    {hfin : G.IsOutLocallyFinite} {B k : ℕ} (htame : G.IsMisereTame hwf hfin)
    (hbdd : ∀ s : V, G.grundy hwf hfin s ≤ B) (hk : B < 2 ^ k) :
    Nat.card (G.MisereQuotient hwf) ≤ 2 ^ k + 2 :=
  (misereQuotient_quotient_bound htame hbdd hk).2

end MisereTame

/-! ### 4. Concrete Benchmark Digraphs and Sharpness Witnesses on `Fin 4` -/

section Witnesses

/-- Concrete misère-tame game digraph on `Fin 4` (`0` sink, `1 → 0`, `2 → 0, 1`, `3 → 1, 2`), whose
vertex `3` is a non-sink zero-Grundy position admitting the `grundy = 1` option `3 → 1`. -/
def tameZeroOneDigraph : Digraph (Fin 4) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 2 ∧ (v = 0 ∨ v = 1)) ∨ (u = 3 ∧ (v = 1 ∨ v = 2))

/-- Adjacency characterization in `tameZeroOneDigraph`. -/
@[simp, grind =]
theorem tameZeroOneDigraph_adj (u v : Fin 4) :
    tameZeroOneDigraph.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 2 ∧ (v = 0 ∨ v = 1)) ∨ (u = 3 ∧ (v = 1 ∨ v = 2)) := .rfl

private instance : DecidableRel tameZeroOneDigraph.Adj := fun u v ↦ by
  rw [tameZeroOneDigraph_adj]; infer_instance

/-- Reverse well-foundedness of `tameZeroOneDigraph`. -/
theorem tameZeroOneDigraph_wellFounded_flip : WellFounded (flip tameZeroOneDigraph.Adj) :=
  wellFounded_flip_of_measure (f := Fin.val) fun {u v} huv ↦ by
    fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- Out-local finiteness of `tameZeroOneDigraph`. -/
theorem tameZeroOneDigraph_isOutLocallyFinite : tameZeroOneDigraph.IsOutLocallyFinite :=
  IsOutLocallyFinite.of_finite tameZeroOneDigraph

/-- `tameZeroOneDigraph` is misère-tame, with vertex `3` providing a non-sink zero-Grundy position.
-/
theorem tameZeroOneDigraph_isMisereTame :
    tameZeroOneDigraph.IsMisereTame tameZeroOneDigraph_wellFounded_flip
      tameZeroOneDigraph_isOutLocallyFinite ∧
      ¬ tameZeroOneDigraph.IsSink 3 ∧
      tameZeroOneDigraph.grundy tameZeroOneDigraph_wellFounded_flip
        tameZeroOneDigraph_isOutLocallyFinite 3 = 0 := by
  let g := tameZeroOneDigraph.grundy tameZeroOneDigraph_wellFounded_flip
    tameZeroOneDigraph_isOutLocallyFinite
  have hg0 : g 0 = 0 := grundy_eq_zero_of_isSink fun v hv ↦ by fin_cases v <;> revert hv <;> decide
  have hg1 : g 1 = 1 := grundy_eq_iff.mpr ⟨fun v hv ↦ by fin_cases v <;> simp_all [g],
    fun b hb ↦ ⟨0, by decide, hg0.trans (by omega)⟩⟩
  have hg2 : g 2 = 2 := grundy_eq_iff.mpr ⟨fun v hv ↦ by fin_cases v <;> simp_all [g],
    fun b hb ↦ if hb0 : b = 0 then ⟨0, by decide, hb0 ▸ hg0⟩
      else ⟨1, by decide, (by omega : b = 1) ▸ hg1⟩⟩
  have hg3 : g 3 = 0 := grundy_eq_iff.mpr ⟨fun v hv ↦ by fin_cases v <;> simp_all [g],
    fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  refine ⟨fun s hns hgs ↦ ?_, fun hs ↦ hs 1 (by decide), hg3⟩
  fin_cases s
  · exact (hns fun v hv ↦ by fin_cases v <;> revert hv <;> decide).elim
  · simp_all [g]
  · simp_all [g]
  · exact ⟨1, by decide, hg1⟩

/-- **Conway's fickle game $0_2 = \{*2\}$ on `Fin 4`.** Vertex `0` is a sink, `1 → 0`,
`2 → 0, 1`, and `3 → 2` exclusively. -/
def fickleZeroTwoDigraph : Digraph (Fin 4) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 2 ∧ (v = 0 ∨ v = 1)) ∨ (u = 3 ∧ v = 2)

/-- Adjacency characterization in `fickleZeroTwoDigraph`. -/
@[simp, grind =]
theorem fickleZeroTwoDigraph_adj (u v : Fin 4) :
    fickleZeroTwoDigraph.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 2 ∧ (v = 0 ∨ v = 1)) ∨ (u = 3 ∧ v = 2) := .rfl

private instance : DecidableRel fickleZeroTwoDigraph.Adj := fun u v ↦ by
  rw [fickleZeroTwoDigraph_adj]; infer_instance

/-- Reverse well-foundedness of `fickleZeroTwoDigraph`. -/
theorem fickleZeroTwoDigraph_wellFounded_flip : WellFounded (flip fickleZeroTwoDigraph.Adj) :=
  wellFounded_flip_of_measure (f := Fin.val) fun {u v} huv ↦ by
    fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- Out-local finiteness of `fickleZeroTwoDigraph`. -/
theorem fickleZeroTwoDigraph_isOutLocallyFinite : fickleZeroTwoDigraph.IsOutLocallyFinite :=
  IsOutLocallyFinite.of_finite fickleZeroTwoDigraph

/-- Exact Grundy values `(g(0), g(1), g(2), g(3)) = (0, 1, 2, 0)` on `fickleZeroTwoDigraph`. -/
theorem grundy_fickleZeroTwoDigraph :
    (fickleZeroTwoDigraph.grundy fickleZeroTwoDigraph_wellFounded_flip
        fickleZeroTwoDigraph_isOutLocallyFinite 0 = 0) ∧
      (fickleZeroTwoDigraph.grundy fickleZeroTwoDigraph_wellFounded_flip
        fickleZeroTwoDigraph_isOutLocallyFinite 1 = 1) ∧
      (fickleZeroTwoDigraph.grundy fickleZeroTwoDigraph_wellFounded_flip
        fickleZeroTwoDigraph_isOutLocallyFinite 2 = 2) ∧
      (fickleZeroTwoDigraph.grundy fickleZeroTwoDigraph_wellFounded_flip
        fickleZeroTwoDigraph_isOutLocallyFinite 3 = 0) := by
  let g := fickleZeroTwoDigraph.grundy fickleZeroTwoDigraph_wellFounded_flip
    fickleZeroTwoDigraph_isOutLocallyFinite
  have hg0 : g 0 = 0 := grundy_eq_zero_of_isSink fun v hv ↦ by fin_cases v <;> revert hv <;> decide
  have hg1 : g 1 = 1 := grundy_eq_iff.mpr ⟨fun v hv ↦ by fin_cases v <;> simp_all [g],
    fun b hb ↦ ⟨0, by decide, hg0.trans (by omega)⟩⟩
  have hg2 : g 2 = 2 := grundy_eq_iff.mpr ⟨fun v hv ↦ by fin_cases v <;> simp_all [g],
    fun b hb ↦ if hb0 : b = 0 then ⟨0, by decide, hb0 ▸ hg0⟩
      else ⟨1, by decide, (by omega : b = 1) ▸ hg1⟩⟩
  have hg3 : g 3 = 0 := grundy_eq_iff.mpr ⟨fun v hv ↦ by fin_cases v <;> simp_all [g],
    fun b hb ↦ (Nat.not_lt_zero b hb).elim⟩
  exact ⟨hg0, hg1, hg2, hg3⟩

/-- `fickleZeroTwoDigraph` is **not** misère-tame. -/
theorem not_isMisereTame_fickleZeroTwoDigraph :
    ¬ fickleZeroTwoDigraph.IsMisereTame fickleZeroTwoDigraph_wellFounded_flip
        fickleZeroTwoDigraph_isOutLocallyFinite := by
  obtain ⟨_, _, hg2, hg3⟩ := grundy_fickleZeroTwoDigraph
  intro htame
  obtain ⟨t, h3t, hgt⟩ := htame (fun hs ↦ hs 2 (by decide)) hg3
  fin_cases t <;> simp_all

/-- **Sharpness of `IsMisereTame` in Bouton's Tame Misère Theorem.** In `fickleZeroTwoDigraph`
($0_2 = \{*2\}$), Bouton's criterion fails both on `{3}` (`grundy 3 = 0 ≤ 1` and
`multisetGrundyXor {3} = 0 ≠ 1`, yet `3` is a misère P-position) and on `(3, 1)` in
`G.cartSum G` (`grundy 3 ≤ 1`, `grundy 1 ≤ 1`, and `grundy 3 ^^^ grundy 1 = 1`, yet `(3, 1)` is a
misère N-position via `(3, 1) → (3, 0)`). -/
theorem fickleZeroTwoDigraph_refutes_tame_bouton :
    let G := fickleZeroTwoDigraph
    let hwf := fickleZeroTwoDigraph_wellFounded_flip
    let hfin := fickleZeroTwoDigraph_isOutLocallyFinite
    ¬ G.IsMisereTame hwf hfin ∧
      G.IsPPosition hwf 3 ∧
      G.IsMiserePPosition hwf 3 ∧
      G.multisetSum.IsMiserePPosition (multisetSum_wellFounded_flip hwf) {3} ∧
      ¬ (if ∀ u ∈ ({3} : Multiset (Fin 4)), G.grundy hwf hfin u ≤ 1 then
          G.multisetGrundyXor hwf hfin {3} = 1
        else
          G.multisetGrundyXor hwf hfin {3} = 0) ∧
      G.grundy hwf hfin 3 ≤ 1 ∧ G.grundy hwf hfin 1 ≤ 1 ∧
      G.grundy hwf hfin 3 ^^^ G.grundy hwf hfin 1 = 1 ∧
      (G.cartSum G).IsMisereNPosition (cartSum_wellFounded_flip hwf hwf) (3, 1) := by
  dsimp only
  obtain ⟨_, hg1, _, hg3⟩ := grundy_fickleZeroTwoDigraph
  let hwf := fickleZeroTwoDigraph_wellFounded_flip
  have hP0 : ¬ fickleZeroTwoDigraph.IsMiserePPosition hwf 0 :=
    not_isMiserePPosition_of_isSink fun v hv ↦ by fin_cases v <;> revert hv <;> decide
  have hP1 : fickleZeroTwoDigraph.IsMiserePPosition hwf 1 :=
    isMiserePPosition_iff_exists_and_forall.mpr ⟨⟨0, by decide⟩, fun v hv ↦ by
      fin_cases v <;> simp_all⟩
  have hP2 : ¬ fickleZeroTwoDigraph.IsMiserePPosition hwf 2 :=
    fun h2 ↦ (isMiserePPosition_iff_exists_and_forall.mp h2).2 1 (by decide) hP1
  have hP3 : fickleZeroTwoDigraph.IsMiserePPosition hwf 3 :=
    isMiserePPosition_iff_exists_and_forall.mpr ⟨⟨2, by decide⟩, fun v hv ↦ by
      fin_cases v <;> simp_all⟩
  let hwfC := cartSum_wellFounded_flip hwf hwf
  have hC00 : ¬ (fickleZeroTwoDigraph.cartSum fickleZeroTwoDigraph).IsMiserePPosition hwfC (0, 0) :=
    not_isMiserePPosition_of_isSink fun ⟨u, v⟩ huv ↦ by fin_cases u <;> fin_cases v <;> simp_all
  have hC10 : (fickleZeroTwoDigraph.cartSum fickleZeroTwoDigraph).IsMiserePPosition hwfC (1, 0) :=
    isMiserePPosition_iff_exists_and_forall.mpr ⟨⟨(0, 0), .inl ⟨by decide, rfl⟩⟩,
      fun ⟨u, v⟩ huv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  have hC20 : ¬ (fickleZeroTwoDigraph.cartSum fickleZeroTwoDigraph).IsMiserePPosition hwfC (2, 0) :=
    fun h ↦ (isMiserePPosition_iff_exists_and_forall.mp h).2 (1, 0) (.inl ⟨by decide, rfl⟩) hC10
  have hC30 : (fickleZeroTwoDigraph.cartSum fickleZeroTwoDigraph).IsMiserePPosition hwfC (3, 0) :=
    isMiserePPosition_iff_exists_and_forall.mpr ⟨⟨(2, 0), .inl ⟨by decide, rfl⟩⟩,
      fun ⟨u, v⟩ huv ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  have hle : ∀ u ∈ ({3} : Multiset (Fin 4)),
      fickleZeroTwoDigraph.grundy hwf fickleZeroTwoDigraph_isOutLocallyFinite u ≤ 1 := by
    intro u hu; rw [Multiset.mem_singleton] at hu; subst hu; omega
  refine ⟨not_isMisereTame_fickleZeroTwoDigraph, grundy_eq_zero_iff_isPPosition.mp hg3, hP3,
    (multisetSum_isMiserePPosition_singleton_iff _ 3).mpr hP3, ?_, by omega, by omega,
    by rw [hg3, hg1]; decide,
    isMisereNPosition_iff.mpr (.inr ⟨(3, 0), .inr ⟨rfl, by decide⟩, hC30⟩)⟩
  rw [ite_eq_left hle, multisetGrundyXor_singleton, hg3]
  decide

end Witnesses

end Digraph
