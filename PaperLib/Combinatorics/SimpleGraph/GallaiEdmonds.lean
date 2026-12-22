module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases

/-!
# Finite-Set Matchings and the Gallai–Edmonds Structure Theorem

This module develops a reusable finite-set matching API on an arbitrary simple graph
`H : SimpleGraph W` restricted to any finite vertex subset `S : Finset W`, together with an
unconditional proof under standard Lean axioms of the **Gallai–Edmonds Structure Theorem** and the
tightness
property of every maximum matching.

A matching on `S` is modeled as a partial involution `m : W → Option W` whose edges lie inside
`S` and are adjacent in `H` (`SimpleGraph.IsMatchOn`). The Gallai–Edmonds partition separates
`S` into:
- `H.gallaiEdmondsD S`: vertices in `S` missed by at least one maximum matching on `S`,
- `H.gallaiEdmondsA S`: vertices in `S \ D` having a neighbor in `D`,
- `S \ (D ∪ A)`: the remaining vertices (matched within themselves by every maximum matching).

Every connected component `K ∈ H.gallaiEdmondsComps S` of `H` induced on `D` is odd (in fact
factor-critical), and
`S.card + (H.gallaiEdmondsA S).card = H.maxMatchedOn S + (H.gallaiEdmondsComps S).card`.
Furthermore, every maximum matching `m` on `S` matches every vertex of `A` into `D` and leaves
each component `K` of `D` with a unique vertex either unmatched or matched outside `K`.

## Main declarations

- `SimpleGraph.IsMatchOn`: predicate for a matching of `H` supported on `S : Finset W`.
- `SimpleGraph.matchedOn`, `SimpleGraph.unmatchedOn`, `SimpleGraph.maxMatchedOn`: counts of
  matched, unmatched, and maximally matched vertices in `S`.
- `SimpleGraph.gallaiEdmondsD`, `SimpleGraph.gallaiEdmondsA`, `SimpleGraph.gallaiEdmondsComps`:
  the Gallai–Edmonds sets `D(H, S)`, `A(H, S)`, and the connected components of `H` on `D(H, S)`.
- `SimpleGraph.gallaiEdmondsComps_props`: structural properties of `H.gallaiEdmondsComps S`
  (nonempty, subset of `D`, induced-connected, adjacency-closed in `D`, pairwise disjoint,
  `biUnion = D`).
- `SimpleGraph.gallai_edmonds_structure`: the Gallai–Edmonds Structure Theorem
  (`∀ K ∈ H.gallaiEdmondsComps S, Odd K.card` and
  `S.card + (H.gallaiEdmondsA S).card = H.maxMatchedOn S + (H.gallaiEdmondsComps S).card`).
- `SimpleGraph.gallai_edmonds_tightness`: every maximum matching matches all of `A` into `D`
  and leaves a unique vertex per component of `D` either unmatched or matched outside `K`.
- `SimpleGraph.gallaiEdmonds_witness_top_fin3`: nontrivial witness on `K₃` (`Fin 3`).
- `SimpleGraph.gallaiEdmonds_witness_path_fin3`: nontrivial witness on `P₃` (`Fin 3`) with
  nonempty `A`.
-/

@[expose] public section

namespace SimpleGraph

open Finset

section MatchOn

variable {W : Type*}

/-- A partial involution `m : W → Option W` is a matching of `H` on a finite vertex set
`S : Finset W` if every assigned pair `(u, v)` satisfies `u ∈ S`, `v ∈ S`, `H.Adj u v`,
and `m v = some u`. -/
def IsMatchOn (H : SimpleGraph W) (S : Finset W) (m : W → Option W) : Prop :=
  (∀ u v, m u = some v → u ∈ S ∧ v ∈ S ∧ H.Adj u v) ∧
  ∀ u v, m u = some v → m v = some u

lemma isMatchOn_def (H : SimpleGraph W) (S : Finset W) (m : W → Option W) :
    H.IsMatchOn S m ↔
      (∀ u v, m u = some v → u ∈ S ∧ v ∈ S ∧ H.Adj u v) ∧
      ∀ u v, m u = some v → m v = some u := Iff.rfl

/-- Number of vertices in `S` matched by `m`. -/
def matchedOn (S : Finset W) (m : W → Option W) : ℕ := (S.filter fun v ↦ (m v).isSome).card

lemma matchedOn_def (S : Finset W) (m : W → Option W) :
    matchedOn S m = (S.filter fun v ↦ (m v).isSome).card := rfl

/-- Number of vertices in `S` left unmatched by `m`. -/
def unmatchedOn (S : Finset W) (m : W → Option W) : ℕ := (S.filter fun v ↦ m v = none).card

lemma unmatchedOn_def (S : Finset W) (m : W → Option W) :
    unmatchedOn S m = (S.filter fun v ↦ m v = none).card := rfl

/-- Maximum number of vertices in `S` covered by a matching of `H` on `S` (twice the
matching number `ν(H[S])`). -/
noncomputable def maxMatchedOn (H : SimpleGraph W) (S : Finset W) : ℕ :=
  sSup {k : ℕ | ∃ m, H.IsMatchOn S m ∧ matchedOn S m = k}

lemma maxMatchedOn_def (H : SimpleGraph W) (S : Finset W) :
    H.maxMatchedOn S = sSup {k : ℕ | ∃ m, H.IsMatchOn S m ∧ matchedOn S m = k} := rfl

@[simp] lemma isMatchOn_none (H : SimpleGraph W) (S : Finset W) :
    H.IsMatchOn S (fun _ ↦ none) :=
  ⟨fun _ _ h ↦ (Option.some_ne_none _ h.symm).elim,
   fun _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩

@[simp] lemma matchedOn_empty (m : W → Option W) : matchedOn (∅ : Finset W) m = 0 := by
  simp [matchedOn]

@[simp] lemma unmatchedOn_empty (m : W → Option W) : unmatchedOn (∅ : Finset W) m = 0 := by
  simp [unmatchedOn]

@[simp] lemma matchedOn_none (S : Finset W) : matchedOn S (fun _ ↦ none) = 0 := by
  simp [matchedOn]

@[simp] lemma unmatchedOn_none (S : Finset W) : unmatchedOn S (fun _ ↦ none) = S.card := by
  simp [unmatchedOn]

lemma matchedOn_add_unmatchedOn (S : Finset W) (m : W → Option W) :
    matchedOn S m + unmatchedOn S m = S.card := by
  have h : (S.filter fun v ↦ m v = none) = S.filter fun v ↦ ¬ (m v).isSome := by ext; simp
  rw [matchedOn, unmatchedOn, h]; exact card_filter_add_card_filter_not _

lemma matchedOn_le_card (S : Finset W) (m : W → Option W) : matchedOn S m ≤ S.card :=
  card_filter_le S _

lemma unmatchedOn_le_card (S : Finset W) (m : W → Option W) : unmatchedOn S m ≤ S.card :=
  card_filter_le S _

lemma isMatchOn_none_of_notMem {H : SimpleGraph W} {S : Finset W} {m : W → Option W}
    (hm : H.IsMatchOn S m) {v : W} (hv : v ∉ S) : m v = none := by
  by_contra hne
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
  exact hv (hm.1 v w hw).1

lemma isMatchOn_mono {H : SimpleGraph W} {S₁ S₂ : Finset W} {m : W → Option W}
    (hm : H.IsMatchOn S₁ m) (hsub : S₁ ⊆ S₂) : H.IsMatchOn S₂ m :=
  ⟨fun u v h ↦ ⟨hsub (hm.1 u v h).1, hsub (hm.1 u v h).2.1, (hm.1 u v h).2.2⟩, hm.2⟩

lemma matchedOn_eq_of_isMatchOn {H : SimpleGraph W} {S₁ S₂ : Finset W}
    {m : W → Option W} (hm : H.IsMatchOn S₁ m) (hsub : S₁ ⊆ S₂) :
    matchedOn S₁ m = matchedOn S₂ m := by
  rw [matchedOn, matchedOn]; congr 1; ext v; simp only [mem_filter]
  refine ⟨fun ⟨hv, h⟩ ↦ ⟨hsub hv, h⟩, fun ⟨_, hmv⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hmv; exact ⟨(hm.1 v w hw).1, hmv⟩

private def addEdgeOn [DecidableEq W] (m : W → Option W) (u v : W) : W → Option W :=
  fun x ↦ if x = u then some v else if x = v then some u else m x

private lemma isMatchOn_addEdgeOn [DecidableEq W] {H : SimpleGraph W} {S : Finset W}
    {m : W → Option W} (hm : H.IsMatchOn S m) {u v : W} (huS : u ∈ S) (hvS : v ∈ S)
    (hadj : H.Adj u v) (hu : m u = none) (hv : m v = none) :
    H.IsMatchOn S (addEdgeOn m u v) := by
  have hne := H.ne_of_adj hadj
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp only [addEdgeOn] at hxy; split_ifs at hxy with h1 h2
    · cases hxy; exact ⟨h1 ▸ huS, hvS, h1 ▸ hadj⟩
    · cases hxy; exact ⟨h2 ▸ hvS, huS, h2 ▸ hadj.symm⟩
    · exact hm.1 x y hxy
  · simp only [addEdgeOn] at hxy ⊢; split_ifs at hxy with h1 h2
    · cases hxy; simp [hne.symm, h1]
    · cases hxy; simp [h2]
    · have hyu : y ≠ u := fun h ↦ by have := hm.2 x y hxy; rw [h, hu] at this; cases this
      have hyv : y ≠ v := fun h ↦ by have := hm.2 x y hxy; rw [h, hv] at this; cases this
      simp [hyu, hyv, hm.2 x y hxy]

private lemma matchedOn_addEdgeOn [DecidableEq W] {S : Finset W} {m : W → Option W} {u v : W}
    (huS : u ∈ S) (hvS : v ∈ S) (hne : u ≠ v) (hu : m u = none) (hv : m v = none) :
    matchedOn S (addEdgeOn m u v) = matchedOn S m + 2 := by
  have hset : S.filter (fun x ↦ (addEdgeOn m u v x).isSome) =
      insert u (insert v (S.filter fun x ↦ (m x).isSome)) := by
    ext x; simp only [mem_filter, mem_insert]
    by_cases hxu : x = u
    · subst hxu; simp [addEdgeOn, huS]
    · by_cases hxv : x = v
      · subst hxv; simp [addEdgeOn, hvS, hne.symm]
      · simp [addEdgeOn, hxu, hxv]
  rw [matchedOn, hset, card_insert_of_notMem (by simp [hne, hu]),
    card_insert_of_notMem (by simp [hv])]; rfl

private def eraseVert [DecidableEq W] (m : W → Option W) (a : W) : W → Option W :=
  fun x ↦ if x = a ∨ m x = some a then none else m x

private lemma isMatchOn_eraseVert [DecidableEq W] {H : SimpleGraph W} {S : Finset W}
    {m : W → Option W} (hm : H.IsMatchOn S m) (a : W) :
    H.IsMatchOn (S.erase a) (eraseVert m a) := by
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩ <;>
    (by_cases h : x = a ∨ m x = some a
     · simp only [eraseVert, h, ↓reduceIte] at hxy; cases hxy)
  · simp only [eraseVert, h, ↓reduceIte] at hxy; push Not at h
    exact ⟨mem_erase.mpr ⟨h.1, (hm.1 x y hxy).1⟩,
      mem_erase.mpr ⟨fun hy ↦ h.2 (hy ▸ hxy), (hm.1 x y hxy).2.1⟩, (hm.1 x y hxy).2.2⟩
  · simp only [eraseVert, h, ↓reduceIte] at hxy; push Not at h
    simp [eraseVert, show y ≠ a from fun hy ↦ h.2 (hy ▸ hxy), h.1, hm.2 x y hxy]

private lemma matchedOn_le_eraseVert_add_two [DecidableEq W] {H : SimpleGraph W} {S : Finset W}
    {m : W → Option W} (hm : H.IsMatchOn S m) (a : W) :
    matchedOn S m ≤ matchedOn (S.erase a) (eraseVert m a) + 2 := by
  let extra : Finset W := insert a (match m a with | none => ∅ | some b => {b})
  have hsub : S.filter (fun x ↦ (m x).isSome) ⊆
      ((S.erase a).filter fun x ↦ (eraseVert m a x).isSome) ∪ extra := fun x hx ↦ by
    obtain ⟨hxS, hmx⟩ := mem_filter.mp hx
    obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hmx
    by_cases hxa : x = a
    · exact mem_union_right _ (hxa ▸ mem_insert_self a _)
    · by_cases hya : y = a
      · exact mem_union_right _ (mem_insert_of_mem (by simp [hya ▸ hm.2 x y hxy]))
      · exact mem_union_left _
          (mem_filter.mpr ⟨mem_erase.mpr ⟨hxa, hxS⟩, by simp [eraseVert, hxa, hxy, hya]⟩)
  have hex : extra.card ≤ 2 := by
    cases hma : m a with
    | none => simp [extra, hma]
    | some b => simp only [extra, hma]; exact (card_insert_le a {b}).trans (by simp)
  rw [matchedOn, matchedOn]; exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

private lemma eraseEdge_props [DecidableEq W] {H : SimpleGraph W} {S T : Finset W}
    {m : W → Option W} (hm : H.IsMatchOn S m) {u v : W} (huv : m u = some v) (hT : T ⊆ S)
    (hTout : ∀ x ∈ S, x ∉ T → x = u ∨ x = v ∨ m x = none) (huT : u ∉ T) :
    H.IsMatchOn T (eraseVert m u) ∧ matchedOn T (eraseVert m u) + 2 = matchedOn S m := by
  have huS := (hm.1 u v huv).1; have hvS := (hm.1 u v huv).2.1
  have hvu := hm.2 u v huv; have hne := H.ne_of_adj (hm.1 u v huv).2.2
  have hmT : H.IsMatchOn T (eraseVert m u) := by
    refine ⟨fun x y hxy ↦ ?_, (isMatchOn_eraseVert hm u).2⟩
    by_cases h : x = u ∨ m x = some u
    · simp only [eraseVert, h, ↓reduceIte] at hxy; cases hxy
    · simp only [eraseVert, h, ↓reduceIte] at hxy; push Not at h
      have hxT : x ∈ T := by_contra fun hx ↦ by
        rcases hTout x (hm.1 x y hxy).1 hx with rfl | rfl | hmn
        · exact h.1 rfl
        · exact h.2 hvu
        · rw [hmn] at hxy; cases hxy
      have hyT : y ∈ T := by_contra fun hy ↦ by
        rcases hTout y (hm.1 x y hxy).2.1 hy with rfl | rfl | hmn
        · exact h.2 hxy
        · exact h.1 (Option.some.inj ((hm.2 x y hxy).symm.trans hvu))
        · rw [hm.2 x y hxy] at hmn; cases hmn
      exact ⟨hxT, hyT, (hm.1 x y hxy).2.2⟩
  refine ⟨hmT, ?_⟩
  have hset : S.filter (fun x ↦ (m x).isSome) =
      insert u (insert v (T.filter fun x ↦ (eraseVert m u x).isSome)) := by
    ext x; simp only [mem_filter, mem_insert]
    by_cases hxu : x = u
    · subst hxu; simp [huS, huv]
    · by_cases hxv : x = v
      · subst hxv; simp [hvS, hvu, hne.symm]
      · have hmxu : m x ≠ some u := fun h ↦ hxv (Option.some.inj ((hm.2 x u h).symm.trans huv))
        simp only [hxu, hxv, false_or, eraseVert, hmxu, or_self, ↓reduceIte]
        refine ⟨fun ⟨hxS, hmx⟩ ↦ ⟨by_contra fun hxT ↦ ?_, hmx⟩,
          fun ⟨hxT, hmx⟩ ↦ ⟨hT hxT, hmx⟩⟩
        rcases hTout x hxS hxT with rfl | rfl | hmn
        · exact hxu rfl
        · exact hxv rfl
        · simp [hmn] at hmx
  rw [show matchedOn S m = (S.filter fun x ↦ (m x).isSome).card from rfl, hset,
    card_insert_of_notMem (by simp [hne, huT]),
    card_insert_of_notMem (by simp only [mem_filter]; simp [eraseVert, hvu])]; rfl

/-- Every matching covers an even number of vertices. -/
theorem even_matchedOn {H : SimpleGraph W} {S : Finset W} {m : W → Option W}
    (hm : H.IsMatchOn S m) : Even (matchedOn S m) := by
  classical
  have haux : ∀ n (T : Finset W), T.card = n →
      ∀ m : W → Option W, H.IsMatchOn T m → Even (matchedOn T m) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hTc m hm
      by_cases h0 : matchedOn T m = 0
      · rw [h0]; exact ⟨0, rfl⟩
      · obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
        obtain ⟨huT, hmu⟩ := mem_filter.mp hu
        obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hmu
        let T' := (T.erase u).erase v
        obtain ⟨hm', hcard⟩ := eraseEdge_props hm huv
          (Subset.trans (erase_subset _ _) (erase_subset _ _))
          (fun x hx hxT' ↦ if h1 : x = u then Or.inl h1 else
            if h2 : x = v then Or.inr (Or.inl h2)
            else False.elim (hxT' (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
          (by simp)
        have hlt : T'.card < n := by
          have := card_erase_lt_of_mem huT
          have : T'.card ≤ (T.erase u).card := card_erase_le; omega
        rw [← hcard]; exact (ih T'.card hlt T' rfl (eraseVert m u) hm').add ⟨1, rfl⟩
  exact haux S.card S rfl m hm

/-- There exists a matching of `H` on `S` achieving `H.maxMatchedOn S`. -/
theorem exists_isMatchOn_maxMatchedOn (H : SimpleGraph W) (S : Finset W) :
    ∃ m, H.IsMatchOn S m ∧ matchedOn S m = H.maxMatchedOn S :=
  Nat.sSup_mem (s := {k : ℕ | ∃ m, H.IsMatchOn S m ∧ matchedOn S m = k})
    ⟨0, fun _ ↦ none, H.isMatchOn_none S, matchedOn_none S⟩
    ⟨S.card, fun _ ⟨_, _, hk⟩ ↦ hk ▸ card_filter_le S _⟩

/-- Every matching on `S` covers at most `H.maxMatchedOn S` vertices. -/
theorem matchedOn_le_maxMatchedOn {H : SimpleGraph W} {S : Finset W} {m : W → Option W}
    (hm : H.IsMatchOn S m) : matchedOn S m ≤ H.maxMatchedOn S :=
  le_csSup ⟨S.card, fun _ ⟨_, _, hk⟩ ↦ hk ▸ card_filter_le S _⟩ ⟨m, hm, rfl⟩

lemma maxMatchedOn_le_card (H : SimpleGraph W) (S : Finset W) : H.maxMatchedOn S ≤ S.card := by
  obtain ⟨m, _, hm⟩ := H.exists_isMatchOn_maxMatchedOn S; exact hm ▸ matchedOn_le_card S m

@[simp] lemma maxMatchedOn_empty (H : SimpleGraph W) : H.maxMatchedOn (∅ : Finset W) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using H.maxMatchedOn_le_card ∅)

lemma even_maxMatchedOn (H : SimpleGraph W) (S : Finset W) : Even (H.maxMatchedOn S) := by
  obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn S; exact hmax ▸ even_matchedOn hm

end MatchOn

/-! ### Gallai–Edmonds Decomposition and Structure Theorem -/

section GallaiEdmonds

variable {W : Type*}

/-- The Gallai–Edmonds set `D(H, S)` of vertices in `S` missed by at least one maximum
matching of `H` on `S`. -/
noncomputable def gallaiEdmondsD (H : SimpleGraph W) (S : Finset W) : Finset W := by
  classical
  exact S.filter fun v ↦
    ∃ m, H.IsMatchOn S m ∧ matchedOn S m = H.maxMatchedOn S ∧ m v = none

lemma gallaiEdmondsD_def (H : SimpleGraph W) (S : Finset W) :
    H.gallaiEdmondsD S =
      @Finset.filter W (fun v ↦
          ∃ m, H.IsMatchOn S m ∧ matchedOn S m = H.maxMatchedOn S ∧ m v = none)
        (Classical.decPred _) S := by classical rfl

@[simp] lemma mem_gallaiEdmondsD {H : SimpleGraph W} {S : Finset W} {v : W} :
    v ∈ H.gallaiEdmondsD S ↔
      v ∈ S ∧ ∃ m, H.IsMatchOn S m ∧ matchedOn S m = H.maxMatchedOn S ∧ m v = none := by
  classical simp [gallaiEdmondsD]

lemma gallaiEdmondsD_subset (H : SimpleGraph W) (S : Finset W) : H.gallaiEdmondsD S ⊆ S :=
  fun _ hv ↦ (mem_gallaiEdmondsD.mp hv).1

/-- The Gallai–Edmonds set `A(H, S)` of vertices in `S \ D(H, S)` adjacent in `H` to some
vertex of `D(H, S)`. -/
noncomputable def gallaiEdmondsA (H : SimpleGraph W) (S : Finset W) : Finset W := by
  classical exact (S \ H.gallaiEdmondsD S).filter fun v ↦ ∃ u ∈ H.gallaiEdmondsD S, H.Adj u v

lemma gallaiEdmondsA_def [DecidableEq W] (H : SimpleGraph W) (S : Finset W) :
    H.gallaiEdmondsA S =
      @Finset.filter W (fun v ↦ ∃ u ∈ H.gallaiEdmondsD S, H.Adj u v)
        (Classical.decPred _) (S \ H.gallaiEdmondsD S) := by ext v; classical simp [gallaiEdmondsA]

@[simp] lemma mem_gallaiEdmondsA {H : SimpleGraph W} {S : Finset W} {v : W} :
    v ∈ H.gallaiEdmondsA S ↔
      v ∈ S ∧ v ∉ H.gallaiEdmondsD S ∧ ∃ u ∈ H.gallaiEdmondsD S, H.Adj u v := by
  classical simp [gallaiEdmondsA, and_assoc]

lemma gallaiEdmondsA_subset (H : SimpleGraph W) (S : Finset W) : H.gallaiEdmondsA S ⊆ S :=
  fun _ hv ↦ (mem_gallaiEdmondsA.mp hv).1

lemma disjoint_gallaiEdmondsD_gallaiEdmondsA (H : SimpleGraph W) (S : Finset W) :
    Disjoint (H.gallaiEdmondsD S) (H.gallaiEdmondsA S) :=
  Finset.disjoint_left.mpr fun _ hvD hvA ↦ (mem_gallaiEdmondsA.mp hvA).2.1 hvD

/-- The connected components of `H` induced on the Gallai–Edmonds set `D(H, S)`. -/
noncomputable def gallaiEdmondsComps (H : SimpleGraph W) (S : Finset W) : Finset (Finset W) := by
  classical
  exact (H.gallaiEdmondsD S).image fun u ↦
    (H.gallaiEdmondsD S).filter fun v ↦
      ∃ (hu : u ∈ H.gallaiEdmondsD S) (hv : v ∈ H.gallaiEdmondsD S),
        (H.induce (H.gallaiEdmondsD S : Set W)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

private def ReachIn (H : SimpleGraph W) (D : Finset W) (u v : W) : Prop :=
  ∃ (hu : u ∈ D) (hv : v ∈ D), (H.induce (D : Set W)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

private noncomputable def compOf (H : SimpleGraph W) (D : Finset W) (u : W) : Finset W := by
  classical exact D.filter fun v ↦ ReachIn H D u v

private noncomputable def inducedComps (H : SimpleGraph W) (D : Finset W) : Finset (Finset W) := by
  classical exact D.image (compOf H D)

private lemma gallaiEdmondsComps_eq_inducedComps (H : SimpleGraph W) (S : Finset W) :
    H.gallaiEdmondsComps S = inducedComps H (H.gallaiEdmondsD S) := by
  classical
  ext K; simp only [gallaiEdmondsComps, inducedComps, compOf, ReachIn, mem_image]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by subst h; ext v; simp⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by subst h; ext v; simp⟩⟩

private lemma mem_compOf {H : SimpleGraph W} {D : Finset W} {u v : W} :
    v ∈ compOf H D u ↔ v ∈ D ∧ ReachIn H D u v := by classical simp [compOf]

private lemma mem_inducedComps {H : SimpleGraph W} {D K : Finset W} :
    K ∈ inducedComps H D ↔ ∃ u ∈ D, compOf H D u = K := by classical simp [inducedComps]

lemma mem_gallaiEdmondsComps_iff {H : SimpleGraph W} {S K : Finset W} :
    K ∈ H.gallaiEdmondsComps S ↔
      ∃ u ∈ H.gallaiEdmondsD S,
        ∀ v, v ∈ K ↔ ∃ (hu : u ∈ H.gallaiEdmondsD S) (hv : v ∈ H.gallaiEdmondsD S),
          (H.induce (H.gallaiEdmondsD S : Set W)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [gallaiEdmondsComps_eq_inducedComps, mem_inducedComps]
  refine ⟨fun ⟨u, hu, hEq⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hv⟩ ↦ ⟨u, hu, ?_⟩⟩
  · intro v; subst hEq; simp only [mem_compOf, ReachIn]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hu', hv', hr⟩ ↦ ⟨hv', hu', hv', hr⟩⟩
  · ext v; rw [mem_compOf, hv v]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hu', hv', hr⟩ ↦ ⟨hv', hu', hv', hr⟩⟩

private lemma compOf_eq_of_mem {H : SimpleGraph W} {D : Finset W} {u v : W}
    (hv : v ∈ compOf H D u) : compOf H D v = compOf H D u := by
  obtain ⟨_, huD, hvD, huv⟩ := mem_compOf.mp hv; ext w; simp only [mem_compOf]
  exact ⟨fun ⟨hwD, _, _, hvw⟩ ↦ ⟨hwD, huD, hwD, huv.trans hvw⟩,
    fun ⟨hwD, _, _, huw⟩ ↦ ⟨hwD, hvD, hwD, huv.symm.trans huw⟩⟩

private lemma inducedComps_props [DecidableEq W] (H : SimpleGraph W) (D : Finset W) :
    (∀ K ∈ inducedComps H D, K.Nonempty ∧ K ⊆ D ∧ (H.induce (K : Set W)).Connected) ∧
    (∀ K ∈ inducedComps H D, ∀ u ∈ K, ∀ v ∈ D, H.Adj u v → v ∈ K) ∧
    (inducedComps H D : Set (Finset W)).PairwiseDisjoint id ∧
    (inducedComps H D).biUnion id = D := by
  classical
  have hbasic : ∀ K ∈ inducedComps H D,
      K.Nonempty ∧ K ⊆ D ∧ (H.induce (K : Set W)).Connected := by
    intro K hK; obtain ⟨u, huD, rfl⟩ := mem_inducedComps.mp hK
    have huK : u ∈ compOf H D u := mem_compOf.mpr ⟨huD, huD, huD, Reachable.refl _⟩
    have : Nonempty (compOf H D u : Set W) := ⟨⟨u, huK⟩⟩
    refine ⟨⟨u, huK⟩, fun v hv ↦ (mem_compOf.mp hv).1, Connected.mk fun x y ↦ ?_⟩
    obtain ⟨_, huD', _, hux⟩ := mem_compOf.mp x.property
    obtain ⟨_, _, _, huy⟩ := mem_compOf.mp y.property; obtain ⟨p⟩ := hux.symm.trans huy
    have hlift : ∀ {a b : (D : Set W)} (q : (H.induce (D : Set W)).Walk a b)
        (ha : a.val ∈ compOf H D u) (hb : b.val ∈ compOf H D u),
        (H.induce (compOf H D u : Set W)).Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
      intro a b q; induction q with
      | nil => intro ha _; exact Reachable.refl _
      | @cons a b c hab q ih =>
        intro ha hc
        have hb : b.val ∈ compOf H D u := by
          obtain ⟨_, _, _, hua⟩ := mem_compOf.mp ha
          exact mem_compOf.mpr ⟨b.property, huD', b.property, hua.trans (Adj.reachable hab)⟩
        exact (Adj.reachable (show (H.induce (compOf H D u : Set W)).Adj
          ⟨a.val, ha⟩ ⟨b.val, hb⟩ from hab)).trans (ih hb hc)
    exact hlift p x.property y.property
  refine ⟨hbasic, fun K hK u hu v hv hadj ↦ ?_, fun K₁ hK₁ K₂ hK₂ hne ↦ ?_, ?_⟩
  · obtain ⟨r, hrD, rfl⟩ := mem_inducedComps.mp hK
    obtain ⟨_, _, _, hru⟩ := mem_compOf.mp hu
    exact mem_compOf.mpr ⟨hv, hrD, hv, hru.trans (Adj.reachable hadj)⟩
  · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨u₁, _, rfl⟩ := mem_inducedComps.mp hK₁
    obtain ⟨u₂, _, rfl⟩ := mem_inducedComps.mp hK₂
    rw [← compOf_eq_of_mem hx₁, compOf_eq_of_mem hx₂]
  · ext v; simp only [mem_biUnion, id_eq, mem_inducedComps]
    exact ⟨fun ⟨_, ⟨_, _, hEq⟩, hvK⟩ ↦ (mem_compOf.mp (hEq ▸ hvK)).1,
      fun hvD ↦ ⟨compOf H D v, ⟨v, hvD, rfl⟩,
        mem_compOf.mpr ⟨hvD, hvD, hvD, Reachable.refl _⟩⟩⟩

/-- The components `H.gallaiEdmondsComps S` partition `H.gallaiEdmondsD S` into nonempty
induced-connected sets closed under `H`-adjacency within `H.gallaiEdmondsD S`. -/
theorem gallaiEdmondsComps_props [DecidableEq W] (H : SimpleGraph W) (S : Finset W) :
    (∀ K ∈ H.gallaiEdmondsComps S,
      K.Nonempty ∧ K ⊆ H.gallaiEdmondsD S ∧ (H.induce (K : Set W)).Connected) ∧
    (∀ K ∈ H.gallaiEdmondsComps S,
      ∀ u ∈ K, ∀ v ∈ H.gallaiEdmondsD S, H.Adj u v → v ∈ K) ∧
    (H.gallaiEdmondsComps S : Set (Finset W)).PairwiseDisjoint id ∧
    (H.gallaiEdmondsComps S).biUnion id = H.gallaiEdmondsD S := by
  rw [gallaiEdmondsComps_eq_inducedComps]; exact inducedComps_props H (H.gallaiEdmondsD S)

/-- Alternating-path swap by strong induction on `S.card`. -/
private lemma altSwap_ind {H : SimpleGraph W} :
    ∀ n (S : Finset W), S.card = n →
    ∀ {m₁ m₂ : W → Option W} {v₀ : W},
      H.IsMatchOn S m₁ → H.IsMatchOn S m₂ → v₀ ∈ S → m₂ v₀ = none →
      (∃ m₂', H.IsMatchOn S m₂' ∧ matchedOn S m₂' = matchedOn S m₂ + 2) ∨
      ∃ z ∈ S, ∃ m₁' m₂',
        (m₁ v₀ = none → z = v₀) ∧
        H.IsMatchOn S m₁' ∧ matchedOn S m₁' = matchedOn S m₁ ∧ m₁' v₀ = none ∧
        (∀ x, x ≠ z → m₁ x = none → m₁' x = none) ∧
        H.IsMatchOn S m₂' ∧ matchedOn S m₂' = matchedOn S m₂ ∧ m₂' z = none := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSc m₁ m₂ v₀ hm₁ hm₂ hv₀S hm₂v₀
    cases h1 : m₁ v₀ with
    | none =>
      exact Or.inr ⟨v₀, hv₀S, m₁, m₂, fun _ ↦ rfl, hm₁, rfl, h1,
        fun _ _ h ↦ h, hm₂, rfl, hm₂v₀⟩
    | some u =>
      have huS := (hm₁.1 v₀ u h1).2.1; have hadj1 := (hm₁.1 v₀ u h1).2.2
      have hv₀u := H.ne_of_adj hadj1; have h1u := hm₁.2 v₀ u h1
      cases h2 : m₂ u with
      | none =>
        exact Or.inl ⟨addEdgeOn m₂ v₀ u,
          isMatchOn_addEdgeOn hm₂ hv₀S huS hadj1 hm₂v₀ h2,
          matchedOn_addEdgeOn hv₀S huS hv₀u hm₂v₀ h2⟩
      | some w =>
        have hwS := (hm₂.1 u w h2).2.1; have hadj2 := (hm₂.1 u w h2).2.2
        have huw := H.ne_of_adj hadj2; have h2w := hm₂.2 u w h2
        have hwv₀ : w ≠ v₀ := fun h ↦ by rw [h, hm₂v₀] at h2w; cases h2w
        let S' := (S.erase v₀).erase u
        have hS'sub : S' ⊆ S := Subset.trans (erase_subset _ _) (erase_subset _ _)
        have hS'lt : S'.card < n := by
          have := card_erase_lt_of_mem hv₀S
          have : S'.card ≤ (S.erase v₀).card := card_erase_le; omega
        have hwS' : w ∈ S' := mem_erase.mpr ⟨huw.symm, mem_erase.mpr ⟨hwv₀, hwS⟩⟩
        have hS'out : ∀ x ∈ S, x ∉ S' → x = v₀ ∨ x = u := fun x hx hx' ↦
          if h1' : x = v₀ then Or.inl h1' else if h2' : x = u then Or.inr h2'
          else False.elim (hx' (mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h1', hx⟩⟩))
        obtain ⟨hm₁r, hm₁rc⟩ := eraseEdge_props hm₁ h1 hS'sub
          (fun x hx hx' ↦ (hS'out x hx hx').imp id Or.inl) (by simp [S'])
        obtain ⟨hm₂r, hm₂rc⟩ := eraseEdge_props hm₂ h2 hS'sub
          (fun x hx hx' ↦ (hS'out x hx hx').elim
            (fun h ↦ Or.inr (Or.inr (h ▸ hm₂v₀))) Or.inl) (by simp [S'])
        have hv₀n : v₀ ∉ S' := by simp [S']
        have hun : u ∉ S' := by simp [S']
        rcases ih S'.card hS'lt S' rfl hm₁r hm₂r hwS' (by simp [eraseVert, h2w]) with
          ⟨m₂'', hm₂'', hm₂''c⟩ |
          ⟨z, hzS', m₁'', m₂'', hzw, hm₁'', hm₁''c, hm₁''w,
            hpres, hm₂'', hm₂''c, hm₂''z⟩
        · have hm₂''v₀ := isMatchOn_none_of_notMem hm₂'' hv₀n
          have hm₂''u := isMatchOn_none_of_notMem hm₂'' hun
          refine Or.inl ⟨addEdgeOn m₂'' v₀ u,
            isMatchOn_addEdgeOn (isMatchOn_mono hm₂'' hS'sub)
              hv₀S huS hadj1 hm₂''v₀ hm₂''u, ?_⟩
          rw [matchedOn_addEdgeOn hv₀S huS hv₀u hm₂''v₀ hm₂''u,
            ← matchedOn_eq_of_isMatchOn hm₂'' hS'sub, hm₂''c]; omega
        · have hm₁''v₀ := isMatchOn_none_of_notMem hm₁'' hv₀n
          have hm₁''u := isMatchOn_none_of_notMem hm₁'' hun
          have hm₂''v₀ := isMatchOn_none_of_notMem hm₂'' hv₀n
          have hm₂''u := isMatchOn_none_of_notMem hm₂'' hun
          refine Or.inr ⟨z, hS'sub hzS', addEdgeOn m₁'' u w, addEdgeOn m₂'' v₀ u,
            fun h ↦ (Option.some_ne_none _ h).elim,
            isMatchOn_addEdgeOn (isMatchOn_mono hm₁'' hS'sub) huS hwS hadj2 hm₁''u hm₁''w,
            (by rw [matchedOn_addEdgeOn huS hwS huw hm₁''u hm₁''w,
              ← matchedOn_eq_of_isMatchOn hm₁'' hS'sub, hm₁''c, hm₁rc]),
            (by simp [addEdgeOn, hv₀u, hwv₀.symm, hm₁''v₀]),
            (fun x hxz hmx ↦ by
              have hxu : x ≠ u := fun h ↦ by rw [h, h1u] at hmx; cases hmx
              have hxw : x ≠ w := fun h ↦
                hxz (h.trans (hzw (by simp [eraseVert, h ▸ hmx])).symm)
              simp [addEdgeOn, hxu, hxw, hpres x hxz (by simp [eraseVert, hmx])]),
            isMatchOn_addEdgeOn (isMatchOn_mono hm₂'' hS'sub)
              hv₀S huS hadj1 hm₂''v₀ hm₂''u,
            (by rw [matchedOn_addEdgeOn hv₀S huS hv₀u hm₂''v₀ hm₂''u,
              ← matchedOn_eq_of_isMatchOn hm₂'' hS'sub, hm₂''c, hm₂rc]),
            (by simp [addEdgeOn, show z ≠ v₀ from fun h ↦ hv₀n (h ▸ hzS'),
              show z ≠ u from fun h ↦ hun (h ▸ hzS'), hm₂''z])⟩

private lemma exists_altSwap_of_isMaxMatchOn {H : SimpleGraph W} {S : Finset W}
    {m₁ m₂ : W → Option W} {v₀ : W} (hm₁ : H.IsMatchOn S m₁)
    (hm₂ : H.IsMatchOn S m₂) (hm₂max : matchedOn S m₂ = H.maxMatchedOn S)
    (hv₀S : v₀ ∈ S) (hv₀₂ : m₂ v₀ = none) :
    ∃ z ∈ S, ∃ m₁' m₂',
      H.IsMatchOn S m₁' ∧ matchedOn S m₁' = matchedOn S m₁ ∧ m₁' v₀ = none ∧
      (∀ x, x ≠ z → m₁ x = none → m₁' x = none) ∧
      H.IsMatchOn S m₂' ∧ matchedOn S m₂' = matchedOn S m₂ ∧ m₂' z = none := by
  rcases altSwap_ind S.card S rfl hm₁ hm₂ hv₀S hv₀₂ with
    ⟨m₂', hm₂', hinc⟩ | ⟨z, hz, m₁', m₂', _, h⟩
  · have := matchedOn_le_maxMatchedOn hm₂'; omega
  · exact ⟨z, hz, m₁', m₂', h⟩

/-- Gallai's lemma: if `H[K]` is connected and every vertex of `K` is missed by some maximum
matching on `K`, then `K.card = H.maxMatchedOn K + 1`. -/
private lemma card_eq_maxMatchedOn_add_one {H : SimpleGraph W} {K : Finset W}
    (hconn : (H.induce (K : Set W)).Connected)
    (hfc : ∀ v ∈ K, ∃ m, H.IsMatchOn K m ∧
      matchedOn K m = H.maxMatchedOn K ∧ m v = none) :
    K.card = H.maxMatchedOn K + 1 := by
  classical
  obtain ⟨⟨v₀, hv₀K⟩⟩ := hconn.nonempty
  obtain ⟨m₀, hm₀, hm₀max, hm₀v₀⟩ := hfc v₀ hv₀K
  have hle1 : H.maxMatchedOn K + 1 ≤ K.card := by
    have : 1 ≤ unmatchedOn K m₀ :=
      card_pos.mpr ⟨v₀, mem_filter.mpr ⟨hv₀K, hm₀v₀⟩⟩
    have := matchedOn_add_unmatchedOn K m₀; omega
  refine le_antisymm ?_ hle1; by_contra hgt; push Not at hgt
  have hP : ∃ d : ℕ, ∃ (m : W → Option W) (u v : (K : Set W)),
      H.IsMatchOn K m ∧ matchedOn K m = H.maxMatchedOn K ∧ u ≠ v ∧
      m u.val = none ∧ m v.val = none ∧ (H.induce (K : Set W)).dist u v = d := by
    have hunm : 1 < unmatchedOn K m₀ := by have := matchedOn_add_unmatchedOn K m₀; omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hunm
    obtain ⟨huK, hmu⟩ := mem_filter.mp hu; obtain ⟨hvK, hmv⟩ := mem_filter.mp hv
    exact ⟨_, m₀, ⟨u, huK⟩, ⟨v, hvK⟩, hm₀, hm₀max,
      fun h ↦ huv (congrArg Subtype.val h), hmu, hmv, rfl⟩
  let d := Nat.find hP
  obtain ⟨m₁, u, v, hm₁, hm₁max, huv, hmu, hmv, hdist⟩ := Nat.find_spec hP
  have hnuv : ¬ (H.induce (K : Set W)).Adj u v := fun hadj ↦ by
    have hle :=
      matchedOn_le_maxMatchedOn (isMatchOn_addEdgeOn hm₁ u.property v.property hadj hmu hmv)
    rw [matchedOn_addEdgeOn u.property v.property (fun h ↦
      huv (Subtype.ext h)) hmu hmv] at hle; omega
  have hd_gt1 : 1 < d := by
    change 1 < Nat.find hP; rw [← hdist]; exact hconn.one_lt_dist_of_ne_of_not_adj huv hnuv
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ huw q =>
    have hdwv_le : (H.induce (K : Set W)).dist w v ≤ d - 1 := by
      have : q.length = d - 1 := by simp only [Walk.length_cons] at hp; omega
      exact ((H.induce (K : Set W)).dist_le q).trans_eq this
    have hmw : (m₁ w.val).isSome := by_contra fun hn ↦ by
      have hmwn := Option.not_isSome_iff_eq_none.mp hn
      have hle :=
        matchedOn_le_maxMatchedOn (isMatchOn_addEdgeOn hm₁ u.property w.property huw hmu hmwn)
      rw [matchedOn_addEdgeOn u.property w.property (fun h ↦
        huw.ne (Subtype.ext h)) hmu hmwn] at hle; omega
    have hwv : w ≠ v := fun h ↦ by rw [h, hmv] at hmw; simp at hmw
    obtain ⟨m₂, hm₂, hm₂max, hm₂w⟩ := hfc w.val w.property
    obtain ⟨z, _, m₁', _, hm₁', hm₁'c, hm₁'w, hpres, _, _, _⟩ :=
      exists_altSwap_of_isMaxMatchOn hm₁ hm₂ hm₂max w.property hm₂w
    by_cases hzv : z = v.val
    · have hm₁'u := hpres u.val (fun h ↦ huv (Subtype.ext (h.trans hzv))) hmu
      have hle :=
        matchedOn_le_maxMatchedOn (isMatchOn_addEdgeOn hm₁' u.property w.property huw hm₁'u hm₁'w)
      have hne_uw : u.val ≠ w.val := fun h ↦ huw.ne (Subtype.ext h)
      rw [matchedOn_addEdgeOn u.property w.property hne_uw hm₁'u hm₁'w] at hle; omega
    · exact Nat.find_min hP (by omega : (H.induce (K : Set W)).dist w v < d)
        ⟨m₁', w, v, hm₁', hm₁'c.trans hm₁max, hwv, hm₁'w,
          hpres v.val (Ne.symm hzv) hmv, rfl⟩

/-- Lovász's stability lemma: deleting `a ∈ H.gallaiEdmondsA S` drops `maxMatchedOn` by `2`
and preserves `gallaiEdmondsD`. -/
private lemma gallai_edmonds_delete_mem_A [DecidableEq W] {H : SimpleGraph W} {S : Finset W}
    {a : W} (ha : a ∈ H.gallaiEdmondsA S) :
    H.maxMatchedOn (S.erase a) + 2 = H.maxMatchedOn S ∧
      H.gallaiEdmondsD (S.erase a) = H.gallaiEdmondsD S := by
  classical
  obtain ⟨haS, haNotD, y, hyD, hay⟩ := mem_gallaiEdmondsA.mp ha
  have hmax : H.maxMatchedOn (S.erase a) + 2 = H.maxMatchedOn S := by
    obtain ⟨m, hm, hmmax⟩ := H.exists_isMatchOn_maxMatchedOn S
    have hge : H.maxMatchedOn S ≤ H.maxMatchedOn (S.erase a) + 2 := by
      rw [← hmmax]
      exact (matchedOn_le_eraseVert_add_two hm a).trans
        (Nat.add_le_add_right (matchedOn_le_maxMatchedOn (isMatchOn_eraseVert hm a)) 2)
    obtain ⟨m', hm', hm'max⟩ := H.exists_isMatchOn_maxMatchedOn (S.erase a)
    have hm'S := isMatchOn_mono hm' (erase_subset a S)
    have hlt : H.maxMatchedOn (S.erase a) < H.maxMatchedOn S := by
      have hle : H.maxMatchedOn (S.erase a) ≤ H.maxMatchedOn S := by
        rw [← hm'max, matchedOn_eq_of_isMatchOn hm' (erase_subset a S)]
        exact matchedOn_le_maxMatchedOn hm'S
      refine lt_of_le_of_ne hle fun heq ↦ haNotD (mem_gallaiEdmondsD.mpr ⟨haS, m', hm'S, ?_,
        isMatchOn_none_of_notMem hm' (notMem_erase a S)⟩)
      rw [← matchedOn_eq_of_isMatchOn hm' (erase_subset a S), hm'max, heq]
    obtain ⟨r₁, hr₁⟩ := hmmax ▸ even_matchedOn hm
    obtain ⟨r₂, hr₂⟩ := hm'max ▸ even_matchedOn hm'; omega
  refine ⟨hmax, ?_⟩; ext x; simp only [mem_gallaiEdmondsD, mem_erase]
  constructor
  · rintro ⟨⟨hxa, hxS⟩, m₁, hm₁, hm₁max, hm₁x⟩
    refine ⟨hxS, ?_⟩; by_contra hxNot
    have hm₁S := isMatchOn_mono hm₁ (erase_subset a S)
    have hm₁c : matchedOn S m₁ + 2 = H.maxMatchedOn S := by
      rw [← matchedOn_eq_of_isMatchOn hm₁ (erase_subset a S), hm₁max, hmax]
    have hm₁a := isMatchOn_none_of_notMem hm₁ (notMem_erase a S)
    obtain ⟨hyS, m₂, hm₂, hm₂max, hm₂y⟩ := mem_gallaiEdmondsD.mp hyD
    have hya : y ≠ a := fun h ↦ haNotD (h ▸ hyD)
    have hyx : y ≠ x := fun h ↦ hxNot ⟨m₂, hm₂, hm₂max, h ▸ hm₂y⟩
    obtain ⟨z, _, m₁', m₂', hm₁', hm₁'c, hm₁'y, hpres, hm₂', hm₂'c, hm₂'z⟩ :=
      exists_altSwap_of_isMaxMatchOn hm₁S hm₂ hm₂max hyS hm₂y
    have hza : a ≠ z := fun h ↦ haNotD (mem_gallaiEdmondsD.mpr
      ⟨haS, m₂', hm₂', hm₂'c.trans hm₂max, h ▸ hm₂'z⟩)
    have hzx : x ≠ z := fun h ↦ hxNot ⟨m₂', hm₂', hm₂'c.trans hm₂max, h ▸ hm₂'z⟩
    exact hxNot ⟨addEdgeOn m₁' y a,
      isMatchOn_addEdgeOn hm₁' hyS haS hay hm₁'y (hpres a hza hm₁a),
      by rw [matchedOn_addEdgeOn hyS haS hya hm₁'y (hpres a hza hm₁a)]; omega,
      by simp [addEdgeOn, hyx.symm, hxa, hpres x hzx hm₁x]⟩
  · rintro ⟨hxS, m, hm, hmmax, hmx⟩
    have hxa : x ≠ a := fun h ↦ haNotD (mem_gallaiEdmondsD.mpr
      ⟨haS, m, hm, hmmax, h ▸ hmx⟩)
    have hm' := isMatchOn_eraseVert hm a
    have := matchedOn_le_maxMatchedOn hm'; have := matchedOn_le_eraseVert_add_two hm a
    refine ⟨⟨hxa, hxS⟩, eraseVert m a, hm', by omega, by simp [eraseVert, hxa, hmx]⟩

private lemma isMatchOn_restrict_closed [DecidableEq W] {H : SimpleGraph W} {S K : Finset W}
    (hclosed : ∀ u ∈ K, ∀ v ∈ S, H.Adj u v → v ∈ K) {m : W → Option W}
    (hm : H.IsMatchOn S m) :
    H.IsMatchOn K (fun x ↦ if x ∈ K then m x else none) ∧
      matchedOn K (fun x ↦ if x ∈ K then m x else none) = matchedOn K m := by
  refine ⟨⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ K
    · simp only [hx, ↓reduceIte] at hxy
      exact ⟨hx, hclosed x hx y (hm.1 x y hxy).2.1 (hm.1 x y hxy).2.2, (hm.1 x y hxy).2.2⟩
    · simp only [hx, ↓reduceIte] at hxy; cases hxy
  · by_cases hx : x ∈ K
    · simp only [hx, ↓reduceIte] at hxy
      simp [hclosed x hx y (hm.1 x y hxy).2.1 (hm.1 x y hxy).2.2, hm.2 x y hxy]
    · simp only [hx, ↓reduceIte] at hxy; cases hxy
  · rw [matchedOn, matchedOn]; congr 1; ext x; simp +contextual

private lemma isMatchOn_splice [DecidableEq W] {H : SimpleGraph W} {S K : Finset W}
    (hKS : K ⊆ S) (hclosed : ∀ u ∈ K, ∀ v ∈ S, H.Adj u v → v ∈ K)
    {m mK : W → Option W} (hm : H.IsMatchOn S m) (hmK : H.IsMatchOn K mK) :
    H.IsMatchOn S (fun x ↦ if x ∈ K then mK x else m x) ∧
      matchedOn S (fun x ↦ if x ∈ K then mK x else m x) + matchedOn K m =
        matchedOn S m + matchedOn K mK := by
  have hm_stay : ∀ u v, m u = some v → (u ∈ K ↔ v ∈ K) := fun u v h ↦
    ⟨fun hu ↦ hclosed u hu v (hm.1 u v h).2.1 (hm.1 u v h).2.2,
     fun hv ↦ hclosed v hv u (hm.1 u v h).1 (hm.1 u v h).2.2.symm⟩
  refine ⟨⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩, ?_⟩
  · dsimp only at huv; split_ifs at huv with hu
    · exact ⟨hKS (hmK.1 u v huv).1, hKS (hmK.1 u v huv).2.1, (hmK.1 u v huv).2.2⟩
    · exact hm.1 u v huv
  · dsimp only at huv ⊢; split_ifs at huv with hu
    · simp [(hmK.1 u v huv).2.1, hmK.2 u v huv]
    · simp [mt (hm_stay u v huv).mpr hu, hm.2 u v huv]
  · have hsplit : ∀ f : W → Option W,
        matchedOn S f = matchedOn K f + ((S \ K).filter fun x ↦ (f x).isSome).card := by
      intro f; rw [matchedOn, matchedOn, ← card_union_of_disjoint
        (disjoint_filter_filter disjoint_sdiff)]
      congr 1; ext x; simp only [mem_filter, mem_union, mem_sdiff]
      by_cases hx : x ∈ K
      · simp [hx, hKS hx]
      · simp [hx]
    have h1 := hsplit (fun x ↦ if x ∈ K then mK x else m x); have h2 := hsplit m
    have heqK : matchedOn K (fun x ↦ if x ∈ K then mK x else m x) = matchedOn K mK := by
      rw [matchedOn, matchedOn]; congr 1; ext x; simp +contextual
    have heqOut : ((S \ K).filter fun x ↦ (if x ∈ K then mK x else m x).isSome) =
        (S \ K).filter fun x ↦ (m x).isSome := by ext x; simp +contextual
    rw [heqK, heqOut] at h1; omega

private lemma gallai_edmonds_structure_aux :
    ∀ k (H : SimpleGraph W) (S : Finset W), (H.gallaiEdmondsA S).card = k →
      (∀ K ∈ H.gallaiEdmondsComps S, Odd K.card) ∧
      S.card + (H.gallaiEdmondsA S).card =
        H.maxMatchedOn S + (H.gallaiEdmondsComps S).card := by
  classical
  intro k; induction k with
  | zero =>
    intro H S hA0; have hAempty := card_eq_zero.mp hA0
    have hDclosed : ∀ u ∈ H.gallaiEdmondsD S,
        ∀ v ∈ S, H.Adj u v → v ∈ H.gallaiEdmondsD S :=
      fun u hu v hv h ↦ by_contra fun hvNot ↦
        notMem_empty v (hAempty ▸ mem_gallaiEdmondsA.mpr ⟨hv, hvNot, u, hu, h⟩)
    obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props S
    have hKclosed : ∀ K ∈ H.gallaiEdmondsComps S,
        ∀ u ∈ K, ∀ v ∈ S, H.Adj u v → v ∈ K :=
      fun K hK u hu v hv h ↦
        hCclosed K hK u hu v (hDclosed u ((hCbasic K hK).2.1 hu) v hv h) h
    have hKfc : ∀ K ∈ H.gallaiEdmondsComps S, K.card = H.maxMatchedOn K + 1 ∧ Odd K.card := by
      intro K hK; have hKS : K ⊆ S := Subset.trans (hCbasic K hK).2.1 (H.gallaiEdmondsD_subset S)
      have hK_eq : K.card = H.maxMatchedOn K + 1 := by
        refine card_eq_maxMatchedOn_add_one (hCbasic K hK).2.2 fun v hvK ↦ ?_
        obtain ⟨_, m, hm, hmmax, hmv⟩ := mem_gallaiEdmondsD.mp ((hCbasic K hK).2.1 hvK)
        obtain ⟨hmK, hmeq⟩ := isMatchOn_restrict_closed (hKclosed K hK) hm
        have hmKmax : matchedOn K (fun x ↦ if x ∈ K then m x else none) = H.maxMatchedOn K := by
          refine le_antisymm (matchedOn_le_maxMatchedOn hmK) ?_
          obtain ⟨mK', hmK', hmK'max⟩ := H.exists_isMatchOn_maxMatchedOn K
          obtain ⟨hsp, hspc⟩ := isMatchOn_splice hKS (hKclosed K hK) hm hmK'
          have := matchedOn_le_maxMatchedOn hsp; omega
        exact ⟨_, hmK, hmKmax, by simp [hvK, hmv]⟩
      obtain ⟨mK, hmK, hmKmax⟩ := H.exists_isMatchOn_maxMatchedOn K
      obtain ⟨r, hr⟩ := hmKmax ▸ even_matchedOn hmK; exact ⟨hK_eq, ⟨r, by omega⟩⟩
    refine ⟨fun K hK ↦ (hKfc K hK).2, ?_⟩
    obtain ⟨m, hm, hmmax⟩ := H.exists_isMatchOn_maxMatchedOn S
    have hcomp_unm : ∀ K ∈ H.gallaiEdmondsComps S, unmatchedOn K m = 1 := fun K hK ↦ by
      have hKS : K ⊆ S := Subset.trans (hCbasic K hK).2.1 (H.gallaiEdmondsD_subset S)
      obtain ⟨hmK, hmeq⟩ := isMatchOn_restrict_closed (hKclosed K hK) hm
      have hle : matchedOn K m ≤ H.maxMatchedOn K := hmeq ▸ matchedOn_le_maxMatchedOn hmK
      obtain ⟨mK', hmK', hmK'max⟩ := H.exists_isMatchOn_maxMatchedOn K
      obtain ⟨hsp, hspc⟩ := isMatchOn_splice hKS (hKclosed K hK) hm hmK'
      have := matchedOn_le_maxMatchedOn hsp; have := matchedOn_add_unmatchedOn K m
      have := (hKfc K hK).1; omega
    have hunm_eq : unmatchedOn S m = (H.gallaiEdmondsComps S).card := by
      have hsub : S.filter (fun v ↦ m v = none) =
          (H.gallaiEdmondsD S).filter (fun v ↦ m v = none) := by
        ext v; simp only [mem_filter, mem_gallaiEdmondsD]
        exact ⟨fun ⟨hvS, hmv⟩ ↦ ⟨⟨hvS, m, hm, hmmax, hmv⟩, hmv⟩,
          fun ⟨⟨hvS, _⟩, hmv⟩ ↦ ⟨hvS, hmv⟩⟩
      conv_lhs => rw [unmatchedOn, hsub, ← hCun]
      rw [filter_biUnion, card_biUnion
        (fun K₁ hK₁ K₂ hK₂ hne ↦ disjoint_filter_filter (hCdisj hK₁ hK₂ hne))]
      simpa [unmatchedOn] using sum_congr rfl fun K hK ↦ hcomp_unm K hK
    have := matchedOn_add_unmatchedOn S m; omega
  | succ k ih =>
    intro H S hAcard
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (H.gallaiEdmondsA S).card)
    have haS := (mem_gallaiEdmondsA.mp ha).1
    obtain ⟨hmax, hDeq⟩ := gallai_edmonds_delete_mem_A ha
    have hAeq : H.gallaiEdmondsA (S.erase a) = (H.gallaiEdmondsA S).erase a := by
      ext x; simp only [mem_gallaiEdmondsA, mem_erase, hDeq]
      exact ⟨fun ⟨⟨hxa, hxS⟩, h1, h2⟩ ↦ ⟨hxa, hxS, h1, h2⟩,
        fun ⟨hxa, hxS, h1, h2⟩ ↦ ⟨⟨hxa, hxS⟩, h1, h2⟩⟩
    obtain ⟨hodd', hform'⟩ := ih H (S.erase a) (by rw [hAeq, card_erase_of_mem ha]; omega)
    have hComps_eq : H.gallaiEdmondsComps (S.erase a) = H.gallaiEdmondsComps S := by
      rw [gallaiEdmondsComps_eq_inducedComps, gallaiEdmondsComps_eq_inducedComps, hDeq]
    rw [hComps_eq] at hodd' hform'
    have hScard : (S.erase a).card + 1 = S.card := by
      rw [card_erase_of_mem haS]; have := card_pos.mpr ⟨a, haS⟩; omega
    have hAcard' : (H.gallaiEdmondsA (S.erase a)).card + 1 = (H.gallaiEdmondsA S).card := by
      rw [hAeq, card_erase_of_mem ha]; omega
    exact ⟨hodd', by omega⟩

/-- **Gallai–Edmonds Structure Theorem** on any finite vertex subset `S`: every component of
`H` induced on `D(H, S)` has odd cardinality, and
`S.card + (H.gallaiEdmondsA S).card = H.maxMatchedOn S + (H.gallaiEdmondsComps S).card`. -/
theorem gallai_edmonds_structure (H : SimpleGraph W) (S : Finset W) :
    (∀ K ∈ H.gallaiEdmondsComps S, Odd K.card) ∧
      S.card + (H.gallaiEdmondsA S).card =
        H.maxMatchedOn S + (H.gallaiEdmondsComps S).card :=
  gallai_edmonds_structure_aux (H.gallaiEdmondsA S).card H S rfl

/-- Tightness of every maximum matching with respect to the Gallai–Edmonds decomposition:
every maximum matching `m` on `S` matches every vertex of `A(H, S)` into `D(H, S)` and
leaves in each component `K ∈ H.gallaiEdmondsComps S` a unique vertex either unmatched or
matched outside `K`. -/
theorem gallai_edmonds_tightness {H : SimpleGraph W} {S : Finset W} {m : W → Option W}
    (hm : H.IsMatchOn S m) (hmax : matchedOn S m = H.maxMatchedOn S) :
    (∀ a ∈ H.gallaiEdmondsA S, ∃ v ∈ H.gallaiEdmondsD S, m a = some v) ∧
      ∀ K ∈ H.gallaiEdmondsComps S,
        ∃! x, x ∈ K ∧ (m x = none ∨ ∃ y, m x = some y ∧ y ∉ K) := by
  classical
  obtain ⟨hodd, hform⟩ := H.gallai_edmonds_structure S
  obtain ⟨hCbasic, hCclosed, hCdisj, _⟩ := H.gallaiEdmondsComps_props S
  let outF (K : Finset W) := K.filter fun x ↦ m x = none ∨ ∃ y, m x = some y ∧ y ∉ K
  let eF (K : Finset W) := K.filter fun x ↦ ∃ a ∈ H.gallaiEdmondsA S, m x = some a
  let uF (K : Finset W) := K.filter fun x ↦ m x = none
  have hout_ge1 : ∀ K ∈ H.gallaiEdmondsComps S, 1 ≤ (outF K).card := fun K hK ↦ by
    let inF := K \ outF K
    have hin_iff : ∀ x, x ∈ inF ↔ x ∈ K ∧ ∃ y ∈ K, m x = some y := fun x ↦ by
      simp only [inF, outF, mem_sdiff, mem_filter]
      cases hx : m x with
      | none => simp
      | some y =>
        simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_or]
        exact ⟨fun ⟨hxK, hn⟩ ↦ ⟨hxK, y, by_contra fun hy ↦ hn ⟨hxK, hy⟩, rfl⟩,
          fun ⟨hxK, y', hy'K, hy'⟩ ↦ ⟨hxK, fun ⟨_, hy⟩ ↦ hy (hy' ▸ hy'K)⟩⟩
    have hin_to : ∀ x y, x ∈ inF → m x = some y → y ∈ inF := fun x y hx hxy ↦ by
      obtain ⟨hxK, z, hzK, hxz⟩ := (hin_iff x).mp hx
      exact (hin_iff y).mpr ⟨Option.some.inj (hxy.symm.trans hxz) ▸ hzK, x, hxK, hm.2 x y hxy⟩
    let mIn : W → Option W := fun x ↦ if x ∈ inF then m x else none
    have hmIn : H.IsMatchOn inF mIn := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩ <;>
        (by_cases hx : x ∈ inF; swap; · simp only [mIn, hx, ↓reduceIte] at hxy; cases hxy)
      · simp only [mIn, hx, ↓reduceIte] at hxy
        exact ⟨hx, hin_to x y hx hxy, (hm.1 x y hxy).2.2⟩
      · simp only [mIn, hx, ↓reduceIte] at hxy; simp [mIn, hin_to x y hx hxy, hm.2 x y hxy]
    have hmeq : matchedOn inF mIn = inF.card := by
      rw [matchedOn]; congr 1; ext x; simp only [mem_filter, mIn]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ by
        obtain ⟨_, y, _, hxy⟩ := (hin_iff x).mp hx; exact ⟨hx, by simp [hx, hxy]⟩⟩
    have hcard : inF.card + (outF K).card = K.card :=
      card_sdiff_add_card_eq_card (filter_subset _ K)
    obtain ⟨r, hr⟩ := hodd K hK; obtain ⟨q, hq⟩ := hmeq ▸ even_matchedOn hmIn; omega
  have hout_sub : ∀ K ∈ H.gallaiEdmondsComps S, outF K ⊆ eF K ∪ uF K := fun K hK x hx ↦ by
    obtain ⟨hxK, hcond⟩ := mem_filter.mp hx
    rcases hcond with hmx | ⟨y, hmx, hyK⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hxK, hmx⟩)
    · have hyNotD : y ∉ H.gallaiEdmondsD S :=
        fun hyD ↦ hyK (hCclosed K hK x hxK y hyD (hm.1 x y hmx).2.2)
      exact mem_union_left _ (mem_filter.mpr ⟨hxK, y, mem_gallaiEdmondsA.mpr
        ⟨(hm.1 x y hmx).2.1, hyNotD, x, (hCbasic K hK).2.1 hxK, (hm.1 x y hmx).2.2⟩, hmx⟩)
  let Eall := (H.gallaiEdmondsComps S).biUnion eF
  have hEall_card : Eall.card = ∑ K ∈ H.gallaiEdmondsComps S, (eF K).card :=
    card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ disjoint_filter_filter (hCdisj hK₁ hK₂ hne)
  let fA : W → W := fun x ↦ (m x).getD x
  have hfA_maps : Set.MapsTo fA (Eall : Set W) (H.gallaiEdmondsA S : Set W) := fun x hx ↦ by
    obtain ⟨_, _, hxE⟩ := mem_biUnion.mp hx
    obtain ⟨_, a, haA, hxa⟩ := mem_filter.mp hxE; simpa [fA, hxa] using haA
  have hfA_inj : Set.InjOn fA (Eall : Set W) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    obtain ⟨_, _, hx₁E⟩ := mem_biUnion.mp hx₁
    obtain ⟨_, _, hx₂E⟩ := mem_biUnion.mp hx₂
    obtain ⟨_, a₁, _, hx₁a⟩ := mem_filter.mp hx₁E
    obtain ⟨_, a₂, _, hx₂a⟩ := mem_filter.mp hx₂E
    simp only [fA, hx₁a, hx₂a, Option.getD_some] at heq; subst heq
    exact Option.some.inj ((hm.2 x₁ a₁ hx₁a).symm.trans (hm.2 x₂ a₁ hx₂a))
  have hsum_e_le : ∑ K ∈ H.gallaiEdmondsComps S, (eF K).card ≤ (H.gallaiEdmondsA S).card := by
    rw [← hEall_card]; exact card_le_card_of_injOn fA hfA_maps hfA_inj
  have hsum_u_le : ∑ K ∈ H.gallaiEdmondsComps S, (uF K).card ≤ unmatchedOn S m := by
    let Uall := (H.gallaiEdmondsComps S).biUnion uF
    have hUcard : Uall.card = ∑ K ∈ H.gallaiEdmondsComps S, (uF K).card :=
      card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ disjoint_filter_filter (hCdisj hK₁ hK₂ hne)
    rw [← hUcard]; refine card_le_card fun x hx ↦ ?_
    obtain ⟨K, hK, hxU⟩ := mem_biUnion.mp hx; obtain ⟨hxK, hmx⟩ := mem_filter.mp hxU
    exact mem_filter.mpr ⟨H.gallaiEdmondsD_subset S ((hCbasic K hK).2.1 hxK), hmx⟩
  have hsum_out_le : ∑ K ∈ H.gallaiEdmondsComps S, (outF K).card ≤
      (∑ K ∈ H.gallaiEdmondsComps S, (eF K).card) +
        ∑ K ∈ H.gallaiEdmondsComps S, (uF K).card := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun K hK ↦ (card_le_card (hout_sub K hK)).trans (card_union_le _ _)
  have hunm_eq : unmatchedOn S m + (H.gallaiEdmondsA S).card =
      (H.gallaiEdmondsComps S).card := by have := matchedOn_add_unmatchedOn S m; omega
  have hsum_ge : (H.gallaiEdmondsComps S).card ≤
      ∑ K ∈ H.gallaiEdmondsComps S, (outF K).card := by
    simpa using sum_le_sum fun K hK ↦ hout_ge1 K hK
  have hEall_eq : Eall.card = (H.gallaiEdmondsA S).card := by omega
  have hA_part : ∀ a ∈ H.gallaiEdmondsA S, ∃ v ∈ H.gallaiEdmondsD S, m a = some v := by
    have himg : Eall.image fA = H.gallaiEdmondsA S := eq_of_subset_of_card_le
      (fun _ ha ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; exact hfA_maps hx)
      (by rw [card_image_of_injOn hfA_inj, hEall_eq])
    intro a ha; obtain ⟨x, hx, hfx⟩ := mem_image.mp (himg.symm ▸ ha)
    obtain ⟨K, hK, hxE⟩ := mem_biUnion.mp hx; obtain ⟨hxK, a', _, hxa'⟩ := mem_filter.mp hxE
    simp only [fA, hxa', Option.getD_some] at hfx
    exact ⟨x, (hCbasic K hK).2.1 hxK, hm.2 x a (hfx ▸ hxa')⟩
  have hout_eq1 : ∀ K ∈ H.gallaiEdmondsComps S, (outF K).card = 1 := fun K hK ↦ by
    by_contra hne
    have hge2 : 2 ≤ (outF K).card := by have := hout_ge1 K hK; omega
    have hsplit := add_sum_erase (H.gallaiEdmondsComps S) (fun K' ↦ (outF K').card) hK
    have hrest : ((H.gallaiEdmondsComps S).erase K).card ≤
        ∑ K' ∈ (H.gallaiEdmondsComps S).erase K, (outF K').card := by
      simpa using sum_le_sum fun K' hK' ↦ hout_ge1 K' (mem_of_mem_erase hK')
    have := card_erase_of_mem hK; have := card_pos.mpr ⟨K, hK⟩; omega
  refine ⟨hA_part, fun K hK ↦ ?_⟩
  obtain ⟨x, hx⟩ := card_eq_one.mp (hout_eq1 K hK)
  exact ⟨x, mem_filter.mp (hx ▸ mem_singleton_self x),
    fun y hy ↦ mem_singleton.mp (hx ▸ mem_filter.mpr hy)⟩

/-! ### Nontrivial Witnesses -/

private lemma fin3_isMatchOn {H : SimpleGraph (Fin 3)} {m : Fin 3 → Option (Fin 3)}
    (h1 : ∀ u v : Fin 3, m u = some v → H.Adj u v)
    (h2 : ∀ u v : Fin 3, m u = some v → m v = some u) :
    H.IsMatchOn Finset.univ m :=
  ⟨fun u v huv ↦ ⟨mem_univ u, mem_univ v, h1 u v huv⟩, h2⟩

private lemma fin3_maxMatchedOn_eq_two {H : SimpleGraph (Fin 3)} {m : Fin 3 → Option (Fin 3)}
    (hm : H.IsMatchOn Finset.univ m) (hc : matchedOn Finset.univ m = 2) :
    H.maxMatchedOn Finset.univ = 2 := by
  have hle := H.maxMatchedOn_le_card Finset.univ
  have hge : 2 ≤ H.maxMatchedOn Finset.univ := hc ▸ matchedOn_le_maxMatchedOn hm
  obtain ⟨r, hr⟩ := H.even_maxMatchedOn Finset.univ
  simp only [card_univ, Fintype.card_fin] at hle; omega

private def pairMatch (a b : Fin 3) : Fin 3 → Option (Fin 3) :=
  fun x ↦ if x = a then some b else if x = b then some a else none

/-- Nontrivial witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`): `maxMatchedOn = 2`,
`D = univ`, `A = ∅`, and there is a single odd component of size `3`. -/
theorem gallaiEdmonds_witness_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).maxMatchedOn Finset.univ = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).gallaiEdmondsD Finset.univ = Finset.univ ∧
      (⊤ : SimpleGraph (Fin 3)).gallaiEdmondsA Finset.univ = ∅ ∧
      ((⊤ : SimpleGraph (Fin 3)).gallaiEdmondsComps Finset.univ).card = 1 := by
  let H : SimpleGraph (Fin 3) := ⊤
  have hm0 : H.IsMatchOn Finset.univ (pairMatch 0 1) := fin3_isMatchOn (by decide) (by decide)
  have hm1 : H.IsMatchOn Finset.univ (pairMatch 0 2) := fin3_isMatchOn (by decide) (by decide)
  have hm2 : H.IsMatchOn Finset.univ (pairMatch 1 2) := fin3_isMatchOn (by decide) (by decide)
  have hmax : H.maxMatchedOn Finset.univ = 2 := fin3_maxMatchedOn_eq_two hm0 (by decide)
  have hD : H.gallaiEdmondsD Finset.univ = Finset.univ := by
    ext v; simp only [mem_gallaiEdmondsD, mem_univ, true_and, iff_true, hmax]
    fin_cases v
    · exact ⟨pairMatch 1 2, hm2, by decide, rfl⟩
    · exact ⟨pairMatch 0 2, hm1, by decide, rfl⟩
    · exact ⟨pairMatch 0 1, hm0, by decide, rfl⟩
  have hA : H.gallaiEdmondsA Finset.univ = ∅ := by ext v; simp [hD]
  have hstruc := (H.gallai_edmonds_structure Finset.univ).2
  rw [hmax, hA, card_univ, Fintype.card_fin, card_empty] at hstruc
  exact ⟨hmax, hD, hA, by
    simpa [H] using (by omega : (H.gallaiEdmondsComps Finset.univ).card = 1)⟩

/-- Nontrivial witness on the 3-vertex path `P₃` (`0 - 1 - 2` on `Fin 3`): `maxMatchedOn = 2`,
`D = {0, 2}`, `A = {1}` (nonempty!), and there are `2` odd singleton components. -/
theorem gallaiEdmonds_witness_path_fin3 :
    let P3 : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel (fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
    P3.maxMatchedOn Finset.univ = 2 ∧
      P3.gallaiEdmondsD Finset.univ = {0, 2} ∧
      P3.gallaiEdmondsA Finset.univ = {1} ∧
      (P3.gallaiEdmondsComps Finset.univ).card = 2 := by
  let P3 : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel (fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
  have hm0 : P3.IsMatchOn Finset.univ (pairMatch 0 1) := fin3_isMatchOn
    (by intro u v h; fin_cases u <;> fin_cases v <;> simp_all [P3, pairMatch]) (by decide)
  have hm2 : P3.IsMatchOn Finset.univ (pairMatch 1 2) := fin3_isMatchOn
    (by intro u v h; fin_cases u <;> fin_cases v <;> simp_all [P3, pairMatch]) (by decide)
  have hmax : P3.maxMatchedOn Finset.univ = 2 := fin3_maxMatchedOn_eq_two hm0 (by decide)
  have h1notD : (1 : Fin 3) ∉ P3.gallaiEdmondsD Finset.univ := by
    rw [mem_gallaiEdmondsD, hmax]; rintro ⟨_, m, hm, hm2c, hm1⟩
    have hzero : matchedOn Finset.univ m = 0 := by
      rw [matchedOn, card_eq_zero, filter_eq_empty_iff]; intro v _
      by_contra hsome; obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp (by simpa using hsome)
      have hadj := (hm.1 v w hvw).2.2
      fin_cases v <;> fin_cases w <;> simp_all [P3]
      · have := hm.2 0 1 hvw; rw [hm1] at this; cases this
      · have := hm.2 2 1 hvw; rw [hm1] at this; cases this
    omega
  have hD : P3.gallaiEdmondsD Finset.univ = {0, 2} := by
    ext v; simp only [mem_insert, mem_singleton]; fin_cases v
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦
        mem_gallaiEdmondsD.mpr ⟨mem_univ _, pairMatch 1 2, hm2, by rw [hmax]; decide, rfl⟩⟩
    · simp [h1notD]
    · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦
        mem_gallaiEdmondsD.mpr ⟨mem_univ _, pairMatch 0 1, hm0, by rw [hmax]; decide, rfl⟩⟩
  have hA : P3.gallaiEdmondsA Finset.univ = {1} := by
    ext v; simp only [mem_gallaiEdmondsA, mem_univ, true_and, hD, mem_insert, mem_singleton]
    fin_cases v
    · simp
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, 0, Or.inl rfl, by simp [P3]⟩⟩
    · simp
  have hstruc := (P3.gallai_edmonds_structure Finset.univ).2
  rw [hmax, hA, card_univ, Fintype.card_fin, card_singleton] at hstruc
  exact ⟨hmax, hD, hA, by
    simpa [P3] using (by omega : (P3.gallaiEdmondsComps Finset.univ).card = 2)⟩

end GallaiEdmonds

end SimpleGraph
