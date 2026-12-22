module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Gallai's Theorem for Vertex-Critical Graphs with Connected Complements

This module proves Gallai's classical lower bound on the order of a finite vertex-critical graph
whose complement is connected: every `k`-vertex-critical finite graph `G` with `Gᶜ.Connected`
satisfies `2 * k - 1 ≤ Fintype.card V` (sharp for `C₅` at `k = 3`), proved unconditionally under
standard Lean axioms via an internal finite-set Gallai–Edmonds decomposition on `Gᶜ`.

## Main declarations

- `SimpleGraph.IsVertexCritical.two_mul_sub_one_le_card_of_connected_compl`: Gallai's theorem
  `2 * k - 1 ≤ Fintype.card V` for `k`-vertex-critical graphs on `[Fintype V]` with connected
  complement.
- `SimpleGraph.IsVertexCritical.two_mul_sub_one_le_natCard_of_connected_compl`: `Nat.card` version
  for any `[Finite V]`.
- `SimpleGraph.isVertexCritical_connected_compl_sharp_cycleGraph_five`: sharpness witness `C₅`.

## References

* Fábio Botler, Cristina G. Fernandes, Carla N. Lintzmayer, Rui A. Lopes, Suchismita Mishra, et
  al., *Immersions of large cliques in graphs with independence number 2 and bounded maximum
  degree*, arXiv:2506.09768 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Internal Matching and Gallai–Edmonds Engine on Finsets -/

section GallaiEdmondsEngine

open Finset

variable {W : Type*}

private def IsMatchOn (H : SimpleGraph W) (S : Finset W) (m : W → Option W) : Prop :=
  (∀ u v, m u = some v → u ∈ S ∧ v ∈ S ∧ H.Adj u v) ∧
  ∀ u v, m u = some v → m v = some u

private def matchedOn (S : Finset W) (m : W → Option W) : ℕ :=
  (S.filter fun v ↦ (m v).isSome).card

private def unmatchedOn (S : Finset W) (m : W → Option W) : ℕ :=
  (S.filter fun v ↦ m v = none).card

private lemma matchedOn_add_unmatchedOn (S : Finset W) (m : W → Option W) :
    matchedOn S m + unmatchedOn S m = S.card := by
  have h : (S.filter fun v ↦ m v = none) = S.filter fun v ↦ ¬ (m v).isSome := by ext; simp
  rw [matchedOn, unmatchedOn, h]; exact card_filter_add_card_filter_not _

private lemma isMatchOn_none_of_notMem {H : SimpleGraph W} {S : Finset W} {m : W → Option W}
    (hm : IsMatchOn H S m) {v : W} (hv : v ∉ S) : m v = none := by
  by_contra hne
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hne)
  exact hv (hm.1 v w hw).1

private lemma isMatchOn_mono {H : SimpleGraph W} {S₁ S₂ : Finset W} {m : W → Option W}
    (hm : IsMatchOn H S₁ m) (hsub : S₁ ⊆ S₂) : IsMatchOn H S₂ m :=
  ⟨fun u v h ↦ ⟨hsub (hm.1 u v h).1, hsub (hm.1 u v h).2.1, (hm.1 u v h).2.2⟩, hm.2⟩

private lemma matchedOn_eq_of_isMatchOn {H : SimpleGraph W} {S₁ S₂ : Finset W}
    {m : W → Option W} (hm : IsMatchOn H S₁ m) (hsub : S₁ ⊆ S₂) :
    matchedOn S₁ m = matchedOn S₂ m := by
  rw [matchedOn, matchedOn]; congr 1; ext v; simp only [mem_filter]
  refine ⟨fun ⟨hv, h⟩ ↦ ⟨hsub hv, h⟩, fun ⟨_, hmv⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hmv; exact ⟨(hm.1 v w hw).1, hmv⟩

private def addEdgeOn [DecidableEq W] (m : W → Option W) (u v : W) : W → Option W :=
  fun x ↦ if x = u then some v else if x = v then some u else m x

private lemma isMatchOn_addEdgeOn [DecidableEq W] {H : SimpleGraph W} {S : Finset W}
    {m : W → Option W} (hm : IsMatchOn H S m) {u v : W} (huS : u ∈ S) (hvS : v ∈ S)
    (hadj : H.Adj u v) (hu : m u = none) (hv : m v = none) :
    IsMatchOn H S (addEdgeOn m u v) := by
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
    {m : W → Option W} (hm : IsMatchOn H S m) (a : W) :
    IsMatchOn H (S.erase a) (eraseVert m a) := by
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · by_cases h : x = a ∨ m x = some a
    · simp only [eraseVert, h, ↓reduceIte] at hxy; cases hxy
    · simp only [eraseVert, h, ↓reduceIte] at hxy; push Not at h
      exact ⟨mem_erase.mpr ⟨h.1, (hm.1 x y hxy).1⟩,
        mem_erase.mpr ⟨fun hy ↦ h.2 (hy ▸ hxy), (hm.1 x y hxy).2.1⟩, (hm.1 x y hxy).2.2⟩
  · by_cases h : x = a ∨ m x = some a
    · simp only [eraseVert, h, ↓reduceIte] at hxy; cases hxy
    · simp only [eraseVert, h, ↓reduceIte] at hxy; push Not at h
      simp [eraseVert, show y ≠ a from fun hy ↦ h.2 (hy ▸ hxy), h.1, hm.2 x y hxy]

private lemma matchedOn_le_eraseVert_add_two [DecidableEq W] {H : SimpleGraph W} {S : Finset W}
    {m : W → Option W} (hm : IsMatchOn H S m) (a : W) :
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
  rw [matchedOn, matchedOn]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

private lemma eraseEdge_props [DecidableEq W] {H : SimpleGraph W} {S T : Finset W}
    {m : W → Option W} (hm : IsMatchOn H S m) {u v : W} (huv : m u = some v) (hT : T ⊆ S)
    (hTout : ∀ x ∈ S, x ∉ T → x = u ∨ x = v ∨ m x = none) (huT : u ∉ T) :
    IsMatchOn H T (eraseVert m u) ∧ matchedOn T (eraseVert m u) + 2 = matchedOn S m := by
  have huS := (hm.1 u v huv).1; have hvS := (hm.1 u v huv).2.1
  have hvu := hm.2 u v huv; have hne := H.ne_of_adj (hm.1 u v huv).2.2
  have hmT : IsMatchOn H T (eraseVert m u) := by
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
      · have hmxu : m x ≠ some u := fun h ↦
          hxv (Option.some.inj ((hm.2 x u h).symm.trans huv))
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

private lemma even_matchedOn {H : SimpleGraph W} {S : Finset W} {m : W → Option W}
    (hm : IsMatchOn H S m) : Even (matchedOn S m) := by
  classical
  have haux : ∀ n (T : Finset W), T.card = n →
      ∀ m : W → Option W, IsMatchOn H T m → Even (matchedOn T m) := fun n ↦ by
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
          (fun x hx hxT' ↦ by
            by_cases h1 : x = u
            · exact Or.inl h1
            · by_cases h2 : x = v
              · exact Or.inr (Or.inl h2)
              · exact False.elim (hxT' (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
          (by simp)
        have hlt : T'.card < n := by
          have := card_erase_lt_of_mem huT
          have : T'.card ≤ (T.erase u).card := card_erase_le; omega
        rw [← hcard]; exact (ih T'.card hlt T' rfl (eraseVert m u) hm').add ⟨1, rfl⟩
  exact haux S.card S rfl m hm

private noncomputable def maxMatchedOn (H : SimpleGraph W) (S : Finset W) : ℕ :=
  sSup {k : ℕ | ∃ m, IsMatchOn H S m ∧ matchedOn S m = k}

private lemma exists_isMatchOn_maxMatchedOn (H : SimpleGraph W) (S : Finset W) :
    ∃ m, IsMatchOn H S m ∧ matchedOn S m = maxMatchedOn H S :=
  Nat.sSup_mem (s := {k : ℕ | ∃ m, IsMatchOn H S m ∧ matchedOn S m = k})
    ⟨0, fun _ ↦ none, ⟨fun _ _ h ↦ (Option.some_ne_none _ h.symm).elim,
      fun _ _ h ↦ (Option.some_ne_none _ h.symm).elim⟩, by simp [matchedOn]⟩
    ⟨S.card, fun _ ⟨_, _, hk⟩ ↦ hk ▸ card_filter_le S _⟩

private lemma matchedOn_le_maxMatchedOn {H : SimpleGraph W} {S : Finset W} {m : W → Option W}
    (hm : IsMatchOn H S m) : matchedOn S m ≤ maxMatchedOn H S :=
  le_csSup ⟨S.card, fun _ ⟨_, _, hk⟩ ↦ hk ▸ card_filter_le S _⟩ ⟨m, hm, rfl⟩

/-- Alternating-path swap by strong induction on `S.card`. -/
private lemma altSwap_ind {H : SimpleGraph W} :
    ∀ n (S : Finset W), S.card = n →
    ∀ {m₁ m₂ : W → Option W} {v₀ : W},
      IsMatchOn H S m₁ → IsMatchOn H S m₂ → v₀ ∈ S → m₂ v₀ = none →
      (∃ m₂', IsMatchOn H S m₂' ∧ matchedOn S m₂' = matchedOn S m₂ + 2) ∨
      ∃ z ∈ S, ∃ m₁' m₂',
        (m₁ v₀ = none → z = v₀) ∧
        IsMatchOn H S m₁' ∧ matchedOn S m₁' = matchedOn S m₁ ∧ m₁' v₀ = none ∧
        (∀ x, x ≠ z → m₁ x = none → m₁' x = none) ∧
        IsMatchOn H S m₂' ∧ matchedOn S m₂' = matchedOn S m₂ ∧ m₂' z = none := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hSc m₁ m₂ v₀ hm₁ hm₂ hv₀S hm₂v₀
    cases h1 : m₁ v₀ with
    | none =>
      exact Or.inr ⟨v₀, hv₀S, m₁, m₂, fun _ ↦ rfl,
        hm₁, rfl, h1, fun _ _ h ↦ h, hm₂, rfl, hm₂v₀⟩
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
        have hS'out : ∀ x ∈ S, x ∉ S' → x = v₀ ∨ x = u := fun x hx hx' ↦ by
          by_cases h1' : x = v₀
          · exact Or.inl h1'
          · by_cases h2' : x = u
            · exact Or.inr h2'
            · exact False.elim (hx' (mem_erase.mpr ⟨h2', mem_erase.mpr ⟨h1', hx⟩⟩))
        obtain ⟨hm₁r, hm₁rc⟩ := eraseEdge_props hm₁ h1 hS'sub
          (fun x hx hx' ↦ (hS'out x hx hx').imp id Or.inl) (by simp [S'])
        obtain ⟨hm₂r, hm₂rc⟩ := eraseEdge_props hm₂ h2 hS'sub
          (fun x hx hx' ↦ (hS'out x hx hx').elim
            (fun h ↦ Or.inr (Or.inr (h ▸ hm₂v₀))) Or.inl) (by simp [S'])
        have hv₀n : v₀ ∉ S' := by simp [S']
        have hun : u ∉ S' := by simp [S']
        rcases ih S'.card hS'lt S' rfl hm₁r hm₂r hwS' (by simp [eraseVert, h2w]) with
          ⟨m₂'', hm₂'', hm₂''c⟩ |
          ⟨z, hzS', m₁'', m₂'', hzw,
            hm₁'', hm₁''c, hm₁''w, hpres, hm₂'', hm₂''c, hm₂''z⟩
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
            isMatchOn_addEdgeOn (isMatchOn_mono hm₁'' hS'sub)
              huS hwS hadj2 hm₁''u hm₁''w,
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
    {m₁ m₂ : W → Option W} {v₀ : W} (hm₁ : IsMatchOn H S m₁)
    (hm₂ : IsMatchOn H S m₂) (hm₂max : matchedOn S m₂ = maxMatchedOn H S)
    (hv₀S : v₀ ∈ S) (hv₀₂ : m₂ v₀ = none) :
    ∃ z ∈ S, ∃ m₁' m₂',
      IsMatchOn H S m₁' ∧ matchedOn S m₁' = matchedOn S m₁ ∧ m₁' v₀ = none ∧
      (∀ x, x ≠ z → m₁ x = none → m₁' x = none) ∧
      IsMatchOn H S m₂' ∧ matchedOn S m₂' = matchedOn S m₂ ∧ m₂' z = none := by
  rcases altSwap_ind S.card S rfl hm₁ hm₂ hv₀S hv₀₂ with
    ⟨m₂', hm₂', hinc⟩ | ⟨z, hz, m₁', m₂', _, h⟩
  · have := matchedOn_le_maxMatchedOn hm₂'; omega
  · exact ⟨z, hz, m₁', m₂', h⟩

/-- Gallai's lemma: if `H[K]` is connected and every vertex of `K` is missed by some maximum
matching on `K`, then `K.card = maxMatchedOn H K + 1`. -/
private lemma card_eq_maxMatchedOn_add_one {H : SimpleGraph W} {K : Finset W}
    (hconn : (H.induce (K : Set W)).Connected)
    (hfc : ∀ v ∈ K, ∃ m, IsMatchOn H K m ∧
      matchedOn K m = maxMatchedOn H K ∧ m v = none) :
    K.card = maxMatchedOn H K + 1 := by
  classical
  obtain ⟨⟨v₀, hv₀K⟩⟩ := hconn.nonempty
  obtain ⟨m₀, hm₀, hm₀max, hm₀v₀⟩ := hfc v₀ hv₀K
  have hle1 : maxMatchedOn H K + 1 ≤ K.card := by
    have : 1 ≤ unmatchedOn K m₀ :=
      card_pos.mpr ⟨v₀, mem_filter.mpr ⟨hv₀K, hm₀v₀⟩⟩
    have := matchedOn_add_unmatchedOn K m₀; omega
  refine le_antisymm ?_ hle1; by_contra hgt; push Not at hgt
  have hP : ∃ d : ℕ, ∃ (m : W → Option W) (u v : (K : Set W)),
      IsMatchOn H K m ∧ matchedOn K m = maxMatchedOn H K ∧ u ≠ v ∧
      m u.val = none ∧ m v.val = none ∧ (H.induce (K : Set W)).dist u v = d := by
    have hunm : 1 < unmatchedOn K m₀ := by have := matchedOn_add_unmatchedOn K m₀; omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hunm
    obtain ⟨huK, hmu⟩ := mem_filter.mp hu; obtain ⟨hvK, hmv⟩ := mem_filter.mp hv
    exact ⟨_, m₀, ⟨u, huK⟩, ⟨v, hvK⟩, hm₀, hm₀max,
      fun h ↦ huv (congrArg Subtype.val h), hmu, hmv, rfl⟩
  let d := Nat.find hP
  obtain ⟨m₁, u, v, hm₁, hm₁max, huv, hmu, hmv, hdist⟩ := Nat.find_spec hP
  have hnuv : ¬ (H.induce (K : Set W)).Adj u v := fun hadj ↦ by
    have hle := matchedOn_le_maxMatchedOn
        (isMatchOn_addEdgeOn hm₁ u.property v.property hadj hmu hmv)
    rw [matchedOn_addEdgeOn u.property v.property (fun h ↦ huv
        (Subtype.ext h)) hmu hmv] at hle; omega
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
      have hle := matchedOn_le_maxMatchedOn
          (isMatchOn_addEdgeOn hm₁ u.property w.property huw hmu hmwn)
      rw [matchedOn_addEdgeOn u.property w.property (fun h ↦ huw.ne
          (Subtype.ext h)) hmu hmwn] at hle
      omega
    have hwv : w ≠ v := fun h ↦ by rw [h, hmv] at hmw; simp at hmw
    obtain ⟨m₂, hm₂, hm₂max, hm₂w⟩ := hfc w.val w.property
    obtain ⟨z, _, m₁', _, hm₁', hm₁'c, hm₁'w, hpres, _, _, _⟩ :=
      exists_altSwap_of_isMaxMatchOn hm₁ hm₂ hm₂max w.property hm₂w
    by_cases hzv : z = v.val
    · have hm₁'u := hpres u.val (fun h ↦ huv (Subtype.ext (h.trans hzv))) hmu
      have hle := matchedOn_le_maxMatchedOn
          (isMatchOn_addEdgeOn hm₁' u.property w.property huw hm₁'u hm₁'w)
      rw [matchedOn_addEdgeOn u.property w.property (fun h ↦ huw.ne
          (Subtype.ext h)) hm₁'u hm₁'w] at hle
      omega
    · exact Nat.find_min hP (by omega : (H.induce (K : Set W)).dist w v < d)
        ⟨m₁', w, v, hm₁', hm₁'c.trans hm₁max, hwv, hm₁'w,
          hpres v.val (Ne.symm hzv) hmv, rfl⟩

private noncomputable def geD (H : SimpleGraph W) (S : Finset W) : Finset W := by
  classical exact S.filter fun v ↦
    ∃ m, IsMatchOn H S m ∧ matchedOn S m = maxMatchedOn H S ∧ m v = none

private noncomputable def geA (H : SimpleGraph W) (S : Finset W) : Finset W := by
  classical exact (S \ geD H S).filter fun v ↦ ∃ u ∈ geD H S, H.Adj u v

private lemma mem_geD {H : SimpleGraph W} {S : Finset W} {v : W} :
    v ∈ geD H S ↔
      v ∈ S ∧ ∃ m, IsMatchOn H S m ∧ matchedOn S m = maxMatchedOn H S ∧ m v = none := by
  classical simp [geD]

private lemma mem_geA {H : SimpleGraph W} {S : Finset W} {v : W} :
    v ∈ geA H S ↔ v ∈ S ∧ v ∉ geD H S ∧ ∃ u ∈ geD H S, H.Adj u v := by
  classical simp [geA, and_assoc]

private def ReachIn (H : SimpleGraph W) (D : Finset W) (u v : W) : Prop :=
  ∃ (hu : u ∈ D) (hv : v ∈ D), (H.induce (D : Set W)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

private noncomputable def compOf (H : SimpleGraph W) (D : Finset W) (u : W) : Finset W := by
  classical exact D.filter fun v ↦ ReachIn H D u v

private noncomputable def comps (H : SimpleGraph W) (D : Finset W) : Finset (Finset W) := by
  classical exact D.image (compOf H D)

private lemma mem_compOf {H : SimpleGraph W} {D : Finset W} {u v : W} :
    v ∈ compOf H D u ↔ v ∈ D ∧ ReachIn H D u v := by classical simp [compOf]

private lemma mem_comps {H : SimpleGraph W} {D K : Finset W} :
    K ∈ comps H D ↔ ∃ u ∈ D, compOf H D u = K := by classical simp [comps]

private lemma compOf_eq_of_mem {H : SimpleGraph W} {D : Finset W} {u v : W}
    (hv : v ∈ compOf H D u) : compOf H D v = compOf H D u := by
  obtain ⟨_, huD, hvD, huv⟩ := mem_compOf.mp hv; ext w; simp only [mem_compOf]
  exact ⟨fun ⟨hwD, _, _, hvw⟩ ↦ ⟨hwD, huD, hwD, huv.trans hvw⟩,
    fun ⟨hwD, _, _, huw⟩ ↦ ⟨hwD, hvD, hwD, huv.symm.trans huw⟩⟩

private lemma comps_props [DecidableEq W] (H : SimpleGraph W) (D : Finset W) :
    (∀ K ∈ comps H D, K.Nonempty ∧ K ⊆ D ∧ (H.induce (K : Set W)).Connected) ∧
    (∀ K ∈ comps H D, ∀ u ∈ K, ∀ v ∈ D, H.Adj u v → v ∈ K) ∧
    (comps H D : Set (Finset W)).PairwiseDisjoint id ∧
    (comps H D).biUnion id = D := by
  classical
  have hbasic : ∀ K ∈ comps H D,
      K.Nonempty ∧ K ⊆ D ∧ (H.induce (K : Set W)).Connected := by
    intro K hK; obtain ⟨u, huD, rfl⟩ := mem_comps.mp hK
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
  have hclosed : ∀ K ∈ comps H D, ∀ u ∈ K, ∀ v ∈ D, H.Adj u v → v ∈ K := by
    intro K hK u hu v hv hadj
    obtain ⟨r, hrD, rfl⟩ := mem_comps.mp hK; obtain ⟨_, _, _, hru⟩ := mem_compOf.mp hu
    exact mem_compOf.mpr ⟨hv, hrD, hv, hru.trans (Adj.reachable hadj)⟩
  have hdisj : (comps H D : Set (Finset W)).PairwiseDisjoint id := by
    intro K₁ hK₁ K₂ hK₂ hne; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    obtain ⟨u₁, _, rfl⟩ := mem_comps.mp hK₁; obtain ⟨u₂, _, rfl⟩ := mem_comps.mp hK₂
    rw [← compOf_eq_of_mem hx₁, compOf_eq_of_mem hx₂]
  have hunion : (comps H D).biUnion id = D := by
    ext v; simp only [mem_biUnion, id_eq, mem_comps]
    exact ⟨fun ⟨_, ⟨_, _, hEq⟩, hvK⟩ ↦ (mem_compOf.mp (hEq ▸ hvK)).1,
      fun hvD ↦ ⟨compOf H D v, ⟨v, hvD, rfl⟩,
        mem_compOf.mpr ⟨hvD, hvD, hvD, Reachable.refl _⟩⟩⟩
  exact ⟨hbasic, hclosed, hdisj, hunion⟩

/-- Lovász's stability lemma: deleting `a ∈ geA H S` drops `maxMatchedOn` by `2` and preserves
`geD`. -/
private lemma gallai_edmonds_delete_mem_geA [DecidableEq W] {H : SimpleGraph W} {S : Finset W}
    {a : W} (ha : a ∈ geA H S) :
    maxMatchedOn H (S.erase a) + 2 = maxMatchedOn H S ∧ geD H (S.erase a) = geD H S := by
  classical
  obtain ⟨haS, haNotD, y, hyD, hay⟩ := mem_geA.mp ha
  have hmax : maxMatchedOn H (S.erase a) + 2 = maxMatchedOn H S := by
    obtain ⟨m, hm, hmmax⟩ := exists_isMatchOn_maxMatchedOn H S
    have hge : maxMatchedOn H S ≤ maxMatchedOn H (S.erase a) + 2 := by
      rw [← hmmax]
      exact (matchedOn_le_eraseVert_add_two hm a).trans
        (Nat.add_le_add_right (matchedOn_le_maxMatchedOn (isMatchOn_eraseVert hm a)) 2)
    obtain ⟨m', hm', hm'max⟩ := exists_isMatchOn_maxMatchedOn H (S.erase a)
    have hm'S := isMatchOn_mono hm' (erase_subset a S)
    have hlt : maxMatchedOn H (S.erase a) < maxMatchedOn H S := by
      have hle : maxMatchedOn H (S.erase a) ≤ maxMatchedOn H S := by
        rw [← hm'max, matchedOn_eq_of_isMatchOn hm' (erase_subset a S)]
        exact matchedOn_le_maxMatchedOn hm'S
      refine lt_of_le_of_ne hle fun heq ↦ haNotD (mem_geD.mpr ⟨haS, m', hm'S, ?_,
        isMatchOn_none_of_notMem hm' (notMem_erase a S)⟩)
      rw [← matchedOn_eq_of_isMatchOn hm' (erase_subset a S), hm'max, heq]
    obtain ⟨r₁, hr₁⟩ := hmmax ▸ even_matchedOn hm
    obtain ⟨r₂, hr₂⟩ := hm'max ▸ even_matchedOn hm'; omega
  refine ⟨hmax, ?_⟩; ext x; simp only [mem_geD, mem_erase]
  constructor
  · rintro ⟨⟨hxa, hxS⟩, m₁, hm₁, hm₁max, hm₁x⟩
    refine ⟨hxS, ?_⟩; by_contra hxNot
    have hm₁S := isMatchOn_mono hm₁ (erase_subset a S)
    have hm₁c : matchedOn S m₁ + 2 = maxMatchedOn H S := by
      rw [← matchedOn_eq_of_isMatchOn hm₁ (erase_subset a S), hm₁max, hmax]
    have hm₁a := isMatchOn_none_of_notMem hm₁ (notMem_erase a S)
    obtain ⟨hyS, m₂, hm₂, hm₂max, hm₂y⟩ := mem_geD.mp hyD
    have hya : y ≠ a := fun h ↦ haNotD (h ▸ hyD)
    have hyx : y ≠ x := fun h ↦ hxNot ⟨m₂, hm₂, hm₂max, h ▸ hm₂y⟩
    obtain ⟨z, _, m₁', m₂', hm₁', hm₁'c, hm₁'y, hpres, hm₂', hm₂'c, hm₂'z⟩ :=
      exists_altSwap_of_isMaxMatchOn hm₁S hm₂ hm₂max hyS hm₂y
    have hza : a ≠ z := fun h ↦
      haNotD (mem_geD.mpr ⟨haS, m₂', hm₂', hm₂'c.trans hm₂max, h ▸ hm₂'z⟩)
    have hzx : x ≠ z := fun h ↦ hxNot ⟨m₂', hm₂', hm₂'c.trans hm₂max, h ▸ hm₂'z⟩
    exact hxNot ⟨addEdgeOn m₁' y a,
      isMatchOn_addEdgeOn hm₁' hyS haS hay hm₁'y (hpres a hza hm₁a),
      by rw [matchedOn_addEdgeOn hyS haS hya hm₁'y (hpres a hza hm₁a)]; omega,
      by simp [addEdgeOn, hyx.symm, hxa, hpres x hzx hm₁x]⟩
  · rintro ⟨hxS, m, hm, hmmax, hmx⟩
    have hxa : x ≠ a := fun h ↦ haNotD (mem_geD.mpr ⟨haS, m, hm, hmmax, h ▸ hmx⟩)
    have hm' := isMatchOn_eraseVert hm a
    have := matchedOn_le_maxMatchedOn hm'; have := matchedOn_le_eraseVert_add_two hm a
    refine ⟨⟨hxa, hxS⟩, eraseVert m a, hm', by omega, by simp [eraseVert, hxa, hmx]⟩

private lemma isMatchOn_restrict_closed [DecidableEq W] {H : SimpleGraph W} {S K : Finset W}
    (hclosed : ∀ u ∈ K, ∀ v ∈ S, H.Adj u v → v ∈ K) {m : W → Option W}
    (hm : IsMatchOn H S m) :
    IsMatchOn H K (fun x ↦ if x ∈ K then m x else none) ∧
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
  · rw [matchedOn, matchedOn]; congr 1; ext x; simp only [mem_filter]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by simpa [hx] using h⟩,
      fun ⟨hx, h⟩ ↦ ⟨hx, by simpa [hx] using h⟩⟩

private lemma isMatchOn_splice [DecidableEq W] {H : SimpleGraph W} {S K : Finset W}
    (hKS : K ⊆ S) (hclosed : ∀ u ∈ K, ∀ v ∈ S, H.Adj u v → v ∈ K)
    {m mK : W → Option W} (hm : IsMatchOn H S m) (hmK : IsMatchOn H K mK) :
    IsMatchOn H S (fun x ↦ if x ∈ K then mK x else m x) ∧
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
      exact ⟨fun ⟨hxS, hf⟩ ↦
          if hx : x ∈ K then Or.inl ⟨hx, hf⟩ else Or.inr ⟨⟨hxS, hx⟩, hf⟩,
        fun h ↦ h.elim (fun ⟨hx, hf⟩ ↦ ⟨hKS hx, hf⟩)
          (fun ⟨⟨hx, _⟩, hf⟩ ↦ ⟨hx, hf⟩)⟩
    have h1 := hsplit (fun x ↦ if x ∈ K then mK x else m x); have h2 := hsplit m
    have heqK : matchedOn K (fun x ↦ if x ∈ K then mK x else m x) = matchedOn K mK := by
      rw [matchedOn, matchedOn]; congr 1; ext x; simp only [mem_filter]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by simpa [hx] using h⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, by simpa [hx] using h⟩⟩
    have heqOut : ((S \ K).filter fun x ↦ (if x ∈ K then mK x else m x).isSome) =
        (S \ K).filter fun x ↦ (m x).isSome := by
      ext x; simp only [mem_filter, mem_sdiff]
      exact ⟨fun ⟨⟨hxS, hxK⟩, h⟩ ↦ ⟨⟨hxS, hxK⟩, by simpa [hxK] using h⟩,
        fun ⟨⟨hxS, hxK⟩, h⟩ ↦ ⟨⟨hxS, hxK⟩, by simpa [hxK] using h⟩⟩
    rw [heqK, heqOut] at h1; omega

/-- Gallai–Edmonds Structure Theorem on any finite vertex subset `S`. -/
private lemma gallai_edmonds_structure :
    ∀ k (H : SimpleGraph W) (S : Finset W), (geA H S).card = k →
      (∀ K ∈ comps H (geD H S), Odd K.card) ∧
      S.card + (geA H S).card = maxMatchedOn H S + (comps H (geD H S)).card := by
  classical
  intro k; induction k with
  | zero =>
    intro H S hA0
    have hAempty := card_eq_zero.mp hA0
    have hDclosed : ∀ u ∈ geD H S, ∀ v ∈ S, H.Adj u v → v ∈ geD H S :=
      fun u hu v hv h ↦ by
      by_contra hvNot
      have : v ∈ geA H S := mem_geA.mpr ⟨hv, hvNot, u, hu, h⟩
      rw [hAempty] at this; exact notMem_empty v this
    obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := comps_props H (geD H S)
    have hKclosed : ∀ K ∈ comps H (geD H S), ∀ u ∈ K, ∀ v ∈ S, H.Adj u v → v ∈ K :=
      fun K hK u hu v hv h ↦
        hCclosed K hK u hu v (hDclosed u ((hCbasic K hK).2.1 hu) v hv h) h
    have hKfc : ∀ K ∈ comps H (geD H S), K.card = maxMatchedOn H K + 1 ∧ Odd K.card := by
      intro K hK
      have hKS : K ⊆ S := Subset.trans (hCbasic K hK).2.1 (fun _ hv ↦ (mem_geD.mp hv).1)
      have hK_eq : K.card = maxMatchedOn H K + 1 := by
        refine card_eq_maxMatchedOn_add_one (hCbasic K hK).2.2 fun v hvK ↦ ?_
        obtain ⟨_, m, hm, hmmax, hmv⟩ := mem_geD.mp ((hCbasic K hK).2.1 hvK)
        obtain ⟨hmK, hmeq⟩ := isMatchOn_restrict_closed (hKclosed K hK) hm
        have hmKmax : matchedOn K (fun x ↦ if x ∈ K then m x else none) =
            maxMatchedOn H K := by
          refine le_antisymm (matchedOn_le_maxMatchedOn hmK) ?_
          obtain ⟨mK', hmK', hmK'max⟩ := exists_isMatchOn_maxMatchedOn H K
          obtain ⟨hsp, hspc⟩ := isMatchOn_splice hKS (hKclosed K hK) hm hmK'
          have := matchedOn_le_maxMatchedOn hsp; omega
        exact ⟨_, hmK, hmKmax, by simp [hvK, hmv]⟩
      obtain ⟨mK, hmK, hmKmax⟩ := exists_isMatchOn_maxMatchedOn H K
      obtain ⟨r, hr⟩ := hmKmax ▸ even_matchedOn hmK; exact ⟨hK_eq, ⟨r, by omega⟩⟩
    refine ⟨fun K hK ↦ (hKfc K hK).2, ?_⟩
    obtain ⟨m, hm, hmmax⟩ := exists_isMatchOn_maxMatchedOn H S
    have hcomp_unm : ∀ K ∈ comps H (geD H S), unmatchedOn K m = 1 := fun K hK ↦ by
      have hKS : K ⊆ S := Subset.trans (hCbasic K hK).2.1 (fun _ hv ↦ (mem_geD.mp hv).1)
      obtain ⟨hmK, hmeq⟩ := isMatchOn_restrict_closed (hKclosed K hK) hm
      have hle : matchedOn K m ≤ maxMatchedOn H K := hmeq ▸ matchedOn_le_maxMatchedOn hmK
      obtain ⟨mK', hmK', hmK'max⟩ := exists_isMatchOn_maxMatchedOn H K
      obtain ⟨hsp, hspc⟩ := isMatchOn_splice hKS (hKclosed K hK) hm hmK'
      have := matchedOn_le_maxMatchedOn hsp; have := matchedOn_add_unmatchedOn K m
      have := (hKfc K hK).1; omega
    have hunm_eq : unmatchedOn S m = (comps H (geD H S)).card := by
      have hsub : S.filter (fun v ↦ m v = none) = (geD H S).filter (fun v ↦ m v = none) := by
        ext v; simp only [mem_filter, mem_geD]
        exact ⟨fun ⟨hvS, hmv⟩ ↦ ⟨⟨hvS, m, hm, hmmax, hmv⟩, hmv⟩,
          fun ⟨⟨hvS, _⟩, hmv⟩ ↦ ⟨hvS, hmv⟩⟩
      conv_lhs => rw [unmatchedOn, hsub, ← hCun]
      rw [filter_biUnion, card_biUnion
        (fun K₁ hK₁ K₂ hK₂ hne ↦ disjoint_filter_filter (hCdisj hK₁ hK₂ hne))]
      simpa [unmatchedOn] using sum_congr rfl fun K hK ↦ hcomp_unm K hK
    have := matchedOn_add_unmatchedOn S m; omega
  | succ k ih =>
    intro H S hAcard
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (geA H S).card)
    have haS := (mem_geA.mp ha).1
    obtain ⟨hmax, hDeq⟩ := gallai_edmonds_delete_mem_geA ha
    have hAeq : geA H (S.erase a) = (geA H S).erase a := by
      ext x; simp only [mem_geA, mem_erase, hDeq]
      exact ⟨fun ⟨⟨hxa, hxS⟩, h1, h2⟩ ↦ ⟨hxa, hxS, h1, h2⟩,
        fun ⟨hxa, hxS, h1, h2⟩ ↦ ⟨⟨hxa, hxS⟩, h1, h2⟩⟩
    have hA'c : (geA H (S.erase a)).card = k := by rw [hAeq, card_erase_of_mem ha]; omega
    obtain ⟨hodd', hform'⟩ := ih H (S.erase a) hA'c; rw [hDeq] at hodd' hform'
    have hScard : (S.erase a).card + 1 = S.card := by
      rw [card_erase_of_mem haS]; have := card_pos.mpr ⟨a, haS⟩; omega
    exact ⟨hodd', by omega⟩

/-- Tightness of every maximum matching with respect to the Gallai–Edmonds partition. -/
private lemma gallai_edmonds_tightness {H : SimpleGraph W} {S : Finset W} {m : W → Option W}
    (hm : IsMatchOn H S m) (hmax : matchedOn S m = maxMatchedOn H S) :
    (∀ a ∈ geA H S, ∃ v ∈ geD H S, m a = some v) ∧
    ∀ K ∈ comps H (geD H S),
      ∃! x, x ∈ K ∧ (m x = none ∨ ∃ y, m x = some y ∧ y ∉ K) := by
  classical
  obtain ⟨hodd, hform⟩ := gallai_edmonds_structure (geA H S).card H S rfl
  obtain ⟨hCbasic, hCclosed, hCdisj, _⟩ := comps_props H (geD H S)
  let outF (K : Finset W) := K.filter fun x ↦ m x = none ∨ ∃ y, m x = some y ∧ y ∉ K
  let eF (K : Finset W) := K.filter fun x ↦ ∃ a ∈ geA H S, m x = some a
  let uF (K : Finset W) := K.filter fun x ↦ m x = none
  have hout_ge1 : ∀ K ∈ comps H (geD H S), 1 ≤ (outF K).card := fun K hK ↦ by
    let inF := K \ outF K
    have hin_iff : ∀ x, x ∈ inF ↔ x ∈ K ∧ ∃ y ∈ K, m x = some y := fun x ↦ by
      simp only [inF, outF, mem_sdiff, mem_filter]; cases hx : m x with
      | none => simp
      | some y =>
        simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_or]
        exact ⟨fun ⟨hxK, hn⟩ ↦ ⟨hxK, y, by_contra fun hy ↦ hn ⟨hxK, hy⟩, rfl⟩,
          fun ⟨hxK, y', hy'K, hy'⟩ ↦ ⟨hxK, fun ⟨_, hy⟩ ↦ hy (hy' ▸ hy'K)⟩⟩
    have hin_to : ∀ x y, x ∈ inF → m x = some y → y ∈ inF := fun x y hx hxy ↦ by
      obtain ⟨hxK, z, hzK, hxz⟩ := (hin_iff x).mp hx
      exact (hin_iff y).mpr ⟨Option.some.inj (hxy.symm.trans hxz) ▸ hzK, x, hxK, hm.2 x y hxy⟩
    let mIn : W → Option W := fun x ↦ if x ∈ inF then m x else none
    have hmIn : IsMatchOn H inF mIn := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · by_cases hx : x ∈ inF
        · simp only [mIn, hx, ↓reduceIte] at hxy
          exact ⟨hx, hin_to x y hx hxy, (hm.1 x y hxy).2.2⟩
        · simp only [mIn, hx, ↓reduceIte] at hxy; cases hxy
      · by_cases hx : x ∈ inF
        · simp only [mIn, hx, ↓reduceIte] at hxy
          simp [mIn, hin_to x y hx hxy, hm.2 x y hxy]
        · simp only [mIn, hx, ↓reduceIte] at hxy; cases hxy
    have hmeq : matchedOn inF mIn = inF.card := by
      rw [matchedOn]; congr 1; ext x; simp only [mem_filter, mIn]
      refine ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, ?_⟩⟩
      obtain ⟨_, y, _, hxy⟩ := (hin_iff x).mp hx; simp [hx, hxy]
    have hcard : inF.card + (outF K).card = K.card :=
      card_sdiff_add_card_eq_card (filter_subset _ K)
    obtain ⟨r, hr⟩ := hodd K hK; obtain ⟨q, hq⟩ := hmeq ▸ even_matchedOn hmIn; omega
  have hout_sub : ∀ K ∈ comps H (geD H S), outF K ⊆ eF K ∪ uF K := fun K hK x hx ↦ by
    obtain ⟨hxK, hcond⟩ := mem_filter.mp hx
    rcases hcond with hmx | ⟨y, hmx, hyK⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hxK, hmx⟩)
    · have hyNotD : y ∉ geD H S := fun hyD ↦ hyK (hCclosed K hK x hxK y hyD (hm.1 x y hmx).2.2)
      exact mem_union_left _ (mem_filter.mpr ⟨hxK, y,
        mem_geA.mpr ⟨(hm.1 x y hmx).2.1, hyNotD, x, (hCbasic K hK).2.1 hxK,
          (hm.1 x y hmx).2.2⟩, hmx⟩)
  let Eall := (comps H (geD H S)).biUnion eF
  have hEall_card : Eall.card = ∑ K ∈ comps H (geD H S), (eF K).card :=
    card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ disjoint_filter_filter (hCdisj hK₁ hK₂ hne)
  have hfA_maps : Set.MapsTo (fun x ↦ (m x).getD x) (Eall : Set W) (geA H S : Set W) := by
    intro x hx; obtain ⟨_, _, hxE⟩ := mem_biUnion.mp hx
    obtain ⟨_, a, haA, hxa⟩ := mem_filter.mp hxE; simpa [hxa] using haA
  have hfA_inj : Set.InjOn (fun x ↦ (m x).getD x) (Eall : Set W) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨_, _, hx₁E⟩ := mem_biUnion.mp hx₁
    obtain ⟨_, _, hx₂E⟩ := mem_biUnion.mp hx₂
    obtain ⟨_, a₁, _, hx₁a⟩ := mem_filter.mp hx₁E
    obtain ⟨_, a₂, _, hx₂a⟩ := mem_filter.mp hx₂E
    simp only [hx₁a, hx₂a, Option.getD_some] at heq; subst heq
    exact Option.some.inj ((hm.2 x₁ a₁ hx₁a).symm.trans (hm.2 x₂ a₁ hx₂a))
  have hsum_e_le : ∑ K ∈ comps H (geD H S), (eF K).card ≤ (geA H S).card := by
    rw [← hEall_card]
    exact card_le_card_of_injOn (fun x ↦ (m x).getD x) hfA_maps hfA_inj
  have hsum_u_le : ∑ K ∈ comps H (geD H S), (uF K).card ≤ unmatchedOn S m := by
    let Uall := (comps H (geD H S)).biUnion uF
    have hUcard : Uall.card = ∑ K ∈ comps H (geD H S), (uF K).card :=
      card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ disjoint_filter_filter (hCdisj hK₁ hK₂ hne)
    rw [← hUcard]; refine card_le_card fun x hx ↦ ?_
    obtain ⟨K, hK, hxU⟩ := mem_biUnion.mp hx; obtain ⟨hxK, hmx⟩ := mem_filter.mp hxU
    exact mem_filter.mpr ⟨(mem_geD.mp ((hCbasic K hK).2.1 hxK)).1, hmx⟩
  have hsum_out_le : ∑ K ∈ comps H (geD H S), (outF K).card ≤
      (∑ K ∈ comps H (geD H S), (eF K).card) + ∑ K ∈ comps H (geD H S), (uF K).card := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun K hK ↦ (card_le_card (hout_sub K hK)).trans (card_union_le _ _)
  have hunm_eq : unmatchedOn S m + (geA H S).card = (comps H (geD H S)).card := by
    have := matchedOn_add_unmatchedOn S m; omega
  have hsum_ge : (comps H (geD H S)).card ≤ ∑ K ∈ comps H (geD H S), (outF K).card := by
    simpa using sum_le_sum fun K hK ↦ hout_ge1 K hK
  have hEall_eq : Eall.card = (geA H S).card := by omega
  have hA_part : ∀ a ∈ geA H S, ∃ v ∈ geD H S, m a = some v := by
    have himg : Eall.image (fun x ↦ (m x).getD x) = geA H S :=
      eq_of_subset_of_card_le
        (fun _ ha ↦ by obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; exact hfA_maps hx)
        (by rw [card_image_of_injOn hfA_inj, hEall_eq])
    intro a ha; obtain ⟨x, hx, hfx⟩ := mem_image.mp (himg.symm ▸ ha)
    obtain ⟨K, hK, hxE⟩ := mem_biUnion.mp hx
    obtain ⟨hxK, a', _, hxa'⟩ := mem_filter.mp hxE
    simp only [hxa', Option.getD_some] at hfx
    exact ⟨x, (hCbasic K hK).2.1 hxK, hm.2 x a (hfx ▸ hxa')⟩
  have hout_eq1 : ∀ K ∈ comps H (geD H S), (outF K).card = 1 := fun K hK ↦ by
    by_contra hne
    have hge2 : 2 ≤ (outF K).card := by have := hout_ge1 K hK; omega
    have hsplit := add_sum_erase (comps H (geD H S)) (fun K' ↦ (outF K').card) hK
    have hrest : ((comps H (geD H S)).erase K).card ≤
        ∑ K' ∈ (comps H (geD H S)).erase K, (outF K').card := by
      simpa using sum_le_sum fun K' hK' ↦ hout_ge1 K' (mem_of_mem_erase hK')
    have := card_erase_of_mem hK; have := card_pos.mpr ⟨K, hK⟩; omega
  refine ⟨hA_part, fun K hK ↦ ?_⟩
  obtain ⟨x, hx⟩ := card_eq_one.mp (hout_eq1 K hK)
  exact ⟨x, mem_filter.mp (hx ▸ mem_singleton_self x),
    fun y hy ↦ mem_singleton.mp (hx ▸ mem_filter.mpr hy)⟩

end GallaiEdmondsEngine

/-! ### 2. Gallai's Theorem for Vertex-Critical Graphs with Connected Complement -/

section GallaiStehlik

open Finset

variable {V : Type*}

private lemma colorable_of_adj_ne [Fintype V] {α : Type*} [DecidableEq α]
    {G : SimpleGraph V} (f : V → α) (hf : ∀ u v, G.Adj u v → f u ≠ f v) :
    G.Colorable (Finset.univ.image f).card := by
  let S := Finset.univ.image f
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  exact ⟨Coloring.mk (fun v ↦ e ⟨f v, mem_image_of_mem f (mem_univ v)⟩)
    fun huv heq ↦ hf _ _ huv (congrArg Subtype.val (e.injective heq))⟩

private def matchClass [DecidableEq V] (m : V → Option V) (v : V) : Finset V :=
  match m v with | none => {v} | some w => {v, w}

private lemma matchClass_ne_of_adj [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    {m : V → Option V} (hm : IsMatchOn Gᶜ W m) {u v : V} (huv : G.Adj u v) :
    matchClass m u ≠ matchClass m v := by
  intro heq; have hne := G.ne_of_adj huv
  cases hmu : m u with
  | none =>
    cases hmv : m v with
    | none => simp only [matchClass, hmu, hmv, singleton_inj] at heq; exact hne heq
    | some w =>
      simp only [matchClass, hmu, hmv] at heq; have hc := congrArg card heq
      rw [card_singleton, card_pair (Gᶜ.ne_of_adj (hm.1 v w hmv).2.2)] at hc; omega
  | some w =>
    cases hmv : m v with
    | none =>
      simp only [matchClass, hmu, hmv] at heq; have hc := congrArg card heq
      rw [card_pair (Gᶜ.ne_of_adj (hm.1 u w hmu).2.2), card_singleton] at hc; omega
    | some w' =>
      simp only [matchClass, hmu, hmv] at heq
      have hv : v ∈ ({u, w} : Finset V) := by rw [heq]; exact mem_insert_self v _
      rcases mem_insert.mp hv with rfl | hvw
      · exact hne rfl
      · exact (hm.1 u w hmu).2.2.2 (mem_singleton.mp hvw ▸ huv)

private lemma card_image_matchClass_mul_two [DecidableEq V] {H : SimpleGraph V} {W : Finset V}
    {m : V → Option V} (hm : IsMatchOn H W m) (S : Finset V)
    (hclosed : ∀ x ∈ S, ∀ y, m x = some y → y ∈ S) :
    2 * (S.image (matchClass m)).card = matchedOn S m + 2 * unmatchedOn S m := by
  let M := S.filter fun x ↦ (m x).isSome
  let U := S.filter fun x ↦ m x = none
  have hsplit : S.image (matchClass m) = M.image (matchClass m) ∪ U.image (matchClass m) := by
    rw [← image_union]; congr 1; ext x; simp only [mem_union, M, U, mem_filter]
    cases m x <;> simp
  have hdisj : Disjoint (M.image (matchClass m)) (U.image (matchClass m)) :=
    Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ by
      obtain ⟨u, huM, rfl⟩ := mem_image.mp hz1; obtain ⟨v, hvU, hvEq⟩ := mem_image.mp hz2
      obtain ⟨w, huw⟩ := Option.isSome_iff_exists.mp (mem_filter.mp huM).2
      have hmv := (mem_filter.mp hvU).2; have hc := congrArg card hvEq
      simp only [matchClass, huw, hmv, card_singleton,
        card_pair (H.ne_of_adj (hm.1 u w huw).2.2)] at hc; omega
  have hUcard : (U.image (matchClass m)).card = unmatchedOn S m := by
    refine card_image_of_injOn fun x hx y hy heq ↦ ?_
    simpa [matchClass, (mem_filter.mp hx).2, (mem_filter.mp hy).2] using heq
  have hMcard : 2 * (M.image (matchClass m)).card = matchedOn S m := by
    have hfib : ∀ e ∈ M.image (matchClass m),
        (M.filter fun x ↦ matchClass m x = e).card = 2 := by
      intro e he; obtain ⟨u, huM, rfl⟩ := mem_image.mp he
      obtain ⟨huS, hmu⟩ := mem_filter.mp huM
      obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hmu
      have hvu := hm.2 u v huv; have hvS := hclosed u huS v huv
      have hset : M.filter (fun x ↦ matchClass m x = matchClass m u) = {u, v} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton, matchClass, huv]
        refine ⟨fun ⟨hxM, hgx⟩ ↦ ?_, ?_⟩
        · obtain ⟨w, hxw⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hxM).2
          have hx : x ∈ ({u, v} : Finset V) := by
            rw [← hgx, hxw]; exact mem_insert_self x _
          exact mem_insert.mp hx |>.imp id mem_singleton.mp
        · rintro (rfl | rfl)
          · exact ⟨huM, by simp [huv]⟩
          · exact ⟨mem_filter.mpr ⟨hvS, by simp [hvu]⟩, by simp [hvu, pair_comm]⟩
      rw [hset, card_pair (H.ne_of_adj (hm.1 u v huv).2.2)]
    have hsum := card_eq_sum_card_fiberwise (f := matchClass m) (s := M)
      (t := M.image (matchClass m)) fun x hx ↦ mem_image_of_mem _ hx
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm] at hsum; exact hsum.symm
  rw [hsplit, card_union_of_disjoint hdisj, hUcard]; omega

private def matchColor [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (c₀ : G.Coloring (Fin k)) (I₃ : Finset (Fin k)) (m : V → Option V) (v : V) :
    Fin k ⊕ Finset V :=
  if c₀ v ∈ I₃ then Sum.inl (c₀ v) else Sum.inr (matchClass m v)

private lemma matchColor_props [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (c₀ : G.Coloring (Fin k)) (I₃ : Finset (Fin k))
    (hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i) (W : Finset V)
    (hW : ∀ v, v ∈ W ↔ c₀ v ∉ I₃) {m : V → Option V} (hm : IsMatchOn Gᶜ W m) :
    (∀ u v, G.Adj u v → matchColor c₀ I₃ m u ≠ matchColor c₀ I₃ m v) ∧
    2 * (Finset.univ.image (matchColor c₀ I₃ m)).card =
      2 * I₃.card + matchedOn W m + 2 * unmatchedOn W m := by
  have hval : ∀ u v, G.Adj u v → matchColor c₀ I₃ m u ≠ matchColor c₀ I₃ m v := by
    intro u v huv; simp only [matchColor]; split_ifs with hu hv hv
    · exact Sum.inl_injective.ne (c₀.valid huv)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact Sum.inr_injective.ne (matchClass_ne_of_adj hm huv)
  have himg : Finset.univ.image (matchColor c₀ I₃ m) =
      I₃.image Sum.inl ∪ (W.image (matchClass m)).image Sum.inr := by
    ext z; simp only [mem_image, mem_univ, true_and, mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩; simp only [matchColor]
      by_cases hv : c₀ v ∈ I₃
      · exact Or.inl ⟨c₀ v, hv, by simp [hv]⟩
      · exact Or.inr ⟨matchClass m v, ⟨v, (hW v).mpr hv, rfl⟩, by simp [hv]⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨S, ⟨v, hvW, rfl⟩, rfl⟩)
      · obtain ⟨v, hcv⟩ := hI₃_ne i hi; exact ⟨v, by simp [matchColor, hcv, hi]⟩
      · exact ⟨v, by simp [matchColor, (hW v).mp hvW]⟩
  have hdisj : Disjoint (I₃.image Sum.inl) ((W.image (matchClass m)).image Sum.inr) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hc⟩ := mem_image.mp h2; cases hc
  refine ⟨hval, ?_⟩
  rw [himg, card_union_of_disjoint hdisj, card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective]
  have := card_image_matchClass_mul_two hm W fun x _ y hxy ↦ (hm.1 x y hxy).2.1; omega

private lemma gallai_base_matching [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hnot_k1 : ¬ G.Colorable (k - 1)) (c₀ : G.Coloring (Fin k))
    (hcls_ne : ∀ i : Fin k, (Finset.univ.filter fun v ↦ c₀ v = i).Nonempty)
    {I₃ : Finset (Fin k)}
    (hI₃_def : I₃ = Finset.univ.filter fun i ↦ 3 ≤ (Finset.univ.filter fun v ↦ c₀ v = i).card)
    {W : Finset V} (hW_iff : ∀ v, v ∈ W ↔ c₀ v ∉ I₃) :
    ∃ m₀ : V → Option V, IsMatchOn Gᶜ W m₀ ∧
      unmatchedOn W m₀ = (Finset.univ.filter fun i : Fin k ↦
        (Finset.univ.filter fun v ↦ c₀ v = i).card = 1).card ∧
      matchedOn W m₀ + 2 * I₃.card + 2 * unmatchedOn W m₀ = 2 * k ∧
      matchedOn W m₀ = maxMatchedOn Gᶜ W := by
  classical
  let cls (i : Fin k) : Finset V := Finset.univ.filter fun v ↦ c₀ v = i
  let sings : Finset (Fin k) := Finset.univ.filter fun i ↦ (cls i).card = 1
  have hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i := fun i _ ↦ by
    obtain ⟨v, hv⟩ := hcls_ne i; exact ⟨v, (mem_filter.mp hv).2⟩
  let m₀ : V → Option V := fun v ↦
    if h : ((cls (c₀ v)).erase v).card = 1 then some (card_eq_one.mp h).choose else none
  have hm₀_spec : ∀ u v, m₀ u = some v →
      c₀ u ∉ I₃ ∧ c₀ v = c₀ u ∧ u ≠ v ∧ cls (c₀ u) = {u, v} := fun u v huv ↦ by
    by_cases h : ((cls (c₀ u)).erase u).card = 1
    · simp only [m₀, h, ↓reduceDIte, Option.some.injEq] at huv
      have hspec := (card_eq_one.mp h).choose_spec; rw [huv] at hspec
      have hv_mem : v ∈ (cls (c₀ u)).erase u := by rw [hspec]; exact mem_singleton_self v
      have hvu := (mem_erase.mp hv_mem).1
      have hcv := (mem_filter.mp (mem_erase.mp hv_mem).2).2
      have hu_in : u ∈ cls (c₀ u) := mem_filter.mpr ⟨mem_univ u, rfl⟩
      have hcl : cls (c₀ u) = {u, v} := by rw [← insert_erase hu_in, hspec]
      refine ⟨fun hi ↦ ?_, hcv, hvu.symm, hcl⟩
      rw [hI₃_def] at hi; have h3 : 3 ≤ (cls (c₀ u)).card := (mem_filter.mp hi).2
      rw [hcl, card_pair hvu.symm] at h3; omega
    · simp only [m₀, h, ↓reduceDIte] at huv; cases huv
  have hm₀ : IsMatchOn Gᶜ W m₀ := by
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · obtain ⟨huI, hcv, hne, _⟩ := hm₀_spec u v huv
      exact ⟨(hW_iff u).mpr huI, (hW_iff v).mpr (hcv.symm ▸ huI),
        ⟨hne, fun hadj ↦ c₀.valid hadj hcv.symm⟩⟩
    · obtain ⟨_, hcv, hne, hcl⟩ := hm₀_spec u v huv
      have he : (cls (c₀ v)).erase v = {u} := by
        rw [hcv, hcl]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hxv, h⟩ ↦ h.resolve_right hxv, fun h ↦ ⟨h ▸ hne, Or.inl h⟩⟩
      have h1 : ((cls (c₀ v)).erase v).card = 1 := by rw [he, card_singleton]
      simp only [m₀, h1, ↓reduceDIte, Option.some.injEq]
      exact singleton_injective ((card_eq_one.mp h1).choose_spec.symm.trans he)
  have hm₀_unm : unmatchedOn W m₀ = sings.card := by
    have hbij : (W.filter fun v ↦ m₀ v = none).image c₀ = sings := by
      ext i; simp only [mem_image, mem_filter, sings, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, ⟨hvW, hmv⟩, rfl⟩
        have hv3 : ¬ 3 ≤ (cls (c₀ v)).card := fun h3 ↦
          (hW_iff v).mp hvW (hI₃_def ▸ mem_filter.mpr ⟨mem_univ _, h3⟩)
        have hne2 : (cls (c₀ v)).card ≠ 2 := fun h2 ↦ by
          have hv_in : v ∈ cls (c₀ v) := mem_filter.mpr ⟨mem_univ v, rfl⟩
          have he1 : ((cls (c₀ v)).erase v).card = 1 := by rw [card_erase_of_mem hv_in, h2]
          simp only [m₀, he1, ↓reduceDIte] at hmv; cases hmv
        have hpos : 0 < (cls (c₀ v)).card := (hcls_ne (c₀ v)).card_pos; omega
      · intro h1; obtain ⟨v, hv⟩ := card_eq_one.mp h1
        have hmem : v ∈ cls i := by rw [hv]; exact mem_singleton_self v
        have hcv : c₀ v = i := (mem_filter.mp hmem).2
        have hv_in : v ∈ cls (c₀ v) := mem_filter.mpr ⟨mem_univ v, rfl⟩
        have he0 : ((cls (c₀ v)).erase v).card = 0 := by rw [card_erase_of_mem hv_in, hcv, h1]
        have hvW : v ∈ W := (hW_iff v).mpr fun hi ↦ by
          rw [hI₃_def] at hi; have h3 : 3 ≤ (cls (c₀ v)).card := (mem_filter.mp hi).2
          rw [hcv, h1] at h3; omega
        exact ⟨v, ⟨hvW, by simp [m₀, he0]⟩, hcv⟩
    have hinj : Set.InjOn c₀ (W.filter fun v ↦ m₀ v = none : Set V) := fun u hu v _ heq ↦ by
      have hu_in : c₀ u ∈ sings := hbij ▸ mem_image_of_mem c₀ hu
      obtain ⟨w, hw⟩ := card_eq_one.mp (mem_filter.mp hu_in).2
      have huw : u ∈ cls (c₀ u) := mem_filter.mpr ⟨mem_univ u, rfl⟩
      have hvw : v ∈ cls (c₀ u) := mem_filter.mpr ⟨mem_univ v, heq.symm⟩
      rw [hw] at huw hvw; exact (mem_singleton.mp huw).trans (mem_singleton.mp hvw).symm
    rw [unmatchedOn, ← hbij, card_image_of_injOn hinj]
  have hm₀_card : matchedOn W m₀ + 2 * I₃.card + 2 * unmatchedOn W m₀ = 2 * k := by
    let J := Finset.univ.filter fun i : Fin k ↦ i ∉ I₃
    have hWsum : W.card = ∑ i ∈ J, (cls i).card := by
      have := card_eq_sum_card_fiberwise (f := c₀) (s := W) (t := J) fun v hv ↦
        mem_filter.mpr ⟨mem_univ _, (hW_iff v).mp hv⟩
      rw [this]; refine sum_congr rfl fun i hi ↦ congrArg card ?_
      ext v; simp only [mem_filter, mem_univ, true_and, cls]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(hW_iff v).mpr (h.symm ▸ (mem_filter.mp hi).2), h⟩⟩
    have hEq2 : ∑ i ∈ J, ((cls i).card + if i ∈ sings then 1 else 0) = 2 * J.card := by
      rw [sum_congr rfl (g := fun _ ↦ 2) fun i hi ↦ ?_, sum_const, smul_eq_mul, mul_comm]
      have hlt3 : ¬ 3 ≤ (cls i).card := fun h3 ↦
        (mem_filter.mp hi).2 (hI₃_def ▸ mem_filter.mpr ⟨mem_univ _, h3⟩)
      have hpos : 0 < (cls i).card := (hcls_ne i).card_pos
      by_cases h1 : i ∈ sings
      · simp only [h1, ↓reduceIte]; have := (mem_filter.mp h1).2; omega
      · simp only [h1, ↓reduceIte]
        have hne1 : (cls i).card ≠ 1 := fun h ↦ h1 (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
    have hsubJ : sings ⊆ J := fun i hi ↦ mem_filter.mpr ⟨mem_univ i, fun h3 ↦ by
      rw [hI₃_def] at h3; have h1 : (cls i).card = 1 := (mem_filter.mp hi).2
      have h3' : 3 ≤ (cls i).card := (mem_filter.mp h3).2; omega⟩
    rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsubJ] at hEq2
    simp only [Nat.cast_id] at hEq2
    have hJI3 : I₃.card + J.card = k := by
      have := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun i ↦ i ∈ I₃)
      simp only [card_univ, Fintype.card_fin] at this
      rw [show (Finset.univ.filter fun i : Fin k ↦ i ∈ I₃) = I₃ by ext; simp] at this; exact this
    have := matchedOn_add_unmatchedOn W m₀; omega
  have hm₀_max : matchedOn W m₀ = maxMatchedOn Gᶜ W := by
    refine le_antisymm (matchedOn_le_maxMatchedOn hm₀) ?_
    obtain ⟨m, hm, hmmax⟩ := exists_isMatchOn_maxMatchedOn Gᶜ W
    obtain ⟨hval, hcard⟩ := matchColor_props c₀ I₃ hI₃_ne W hW_iff hm
    have hge : k ≤ (Finset.univ.image (matchColor c₀ I₃ m)).card := by
      by_contra hlt'; exact hnot_k1 ((colorable_of_adj_ne _ hval).mono (by omega))
    have := matchedOn_add_unmatchedOn W m
    have := matchedOn_add_unmatchedOn W m₀; omega
  exact ⟨m₀, hm₀, hm₀_unm, hm₀_card, hm₀_max⟩

private lemma gallai_no_edge_D_to_large [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hnot_k1 : ¬ G.Colorable (k - 1)) (c₀ : G.Coloring (Fin k))
    (hcls_ne : ∀ i : Fin k, (Finset.univ.filter fun v ↦ c₀ v = i).Nonempty)
    (hs₀_min : ∀ c : G.Coloring (Fin k),
      (Finset.univ.filter fun i : Fin k ↦
        (Finset.univ.filter fun v ↦ c₀ v = i).card = 1).card ≤
      (Finset.univ.filter fun i : Fin k ↦
        (Finset.univ.filter fun v ↦ c v = i).card = 1).card)
    {I₃ : Finset (Fin k)}
    (hI₃_def : I₃ = Finset.univ.filter fun i ↦ 3 ≤ (Finset.univ.filter fun v ↦ c₀ v = i).card)
    {W : Finset V} (hW_iff : ∀ v, v ∈ W ↔ c₀ v ∉ I₃) {m₀ : V → Option V}
    (hm₀_unm : unmatchedOn W m₀ = (Finset.univ.filter fun i : Fin k ↦
      (Finset.univ.filter fun v ↦ c₀ v = i).card = 1).card)
    (hm₀_card : matchedOn W m₀ + 2 * I₃.card + 2 * unmatchedOn W m₀ = 2 * k)
    (hm₀_max : matchedOn W m₀ = maxMatchedOn Gᶜ W) :
    ∀ x ∈ geD Gᶜ W, ∀ u, c₀ u ∈ I₃ → ¬ Gᶜ.Adj x u := by
  classical
  have hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i := fun i _ ↦ by
    obtain ⟨v, hv⟩ := hcls_ne i; exact ⟨v, (mem_filter.mp hv).2⟩
  intro x hxD u huI hadj
  obtain ⟨hxW, m, hm, hmmax, hmx⟩ := mem_geD.mp hxD
  obtain ⟨hval, hcard⟩ := matchColor_props c₀ I₃ hI₃_ne W hW_iff hm
  have hadd := matchedOn_add_unmatchedOn W m
  have hadd0 := matchedOn_add_unmatchedOn W m₀
  have himg_k : (Finset.univ.image (matchColor c₀ I₃ m)).card = k := by omega
  have hfx : matchColor c₀ I₃ m x = Sum.inr {x} := by
    simp [matchColor, (hW_iff x).mp hxW, matchClass, hmx]
  have hfibS : ∀ v, matchColor c₀ I₃ m v = Sum.inr {x} → v = x := fun v hv ↦ by
    by_cases hvI : c₀ v ∈ I₃
    · simp only [matchColor, hvI, ↓reduceIte] at hv; cases hv
    · simp only [matchColor, hvI, ↓reduceIte, Sum.inr.injEq] at hv
      cases hmv : m v with
      | none => simpa [matchClass, hmv] using hv
      | some w =>
        simp only [matchClass, hmv] at hv; have hc := congrArg card hv
        rw [card_pair (Gᶜ.ne_of_adj (hm.1 v w hmv).2.2), card_singleton] at hc; omega
  let f' := Function.update (matchColor c₀ I₃ m) u (Sum.inr {x})
  have hf'_val : ∀ v₁ v₂, G.Adj v₁ v₂ → f' v₁ ≠ f' v₂ := fun v₁ v₂ huv ↦ by
    by_cases h1 : v₁ = u
    · subst h1
      simp only [f', Function.update_self, Function.update_of_ne (G.ne_of_adj huv).symm]
      intro heq; exact hadj.2 ((hfibS v₂ heq.symm) ▸ huv.symm)
    · by_cases h2 : v₂ = u
      · subst h2; simp only [f', Function.update_self, Function.update_of_ne h1]
        intro heq; exact hadj.2 ((hfibS v₁ heq) ▸ huv)
      · simp only [f', Function.update_of_ne h1, Function.update_of_ne h2]; exact hval v₁ v₂ huv
  have hf'_sub : Finset.univ.image f' ⊆ Finset.univ.image (matchColor c₀ I₃ m) := by
    intro _ hz; obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    by_cases hvu : v = u
    · subst hvu; exact mem_image.mpr ⟨x, mem_univ x, by simp [f', hfx]⟩
    · exact mem_image.mpr ⟨v, mem_univ v, by simp [f', Function.update_of_ne hvu]⟩
  have hf'_k : (Finset.univ.image f').card = k := by
    have hle := (card_le_card hf'_sub).trans_eq himg_k
    have hge : k ≤ (Finset.univ.image f').card := by
      by_contra hlt'; exact hnot_k1 ((colorable_of_adj_ne f' hf'_val).mono (by omega))
    omega
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe (Finset.univ.image f')).trans hf'_k)
  let c' : G.Coloring (Fin k) := Coloring.mk
    (fun v ↦ e ⟨f' v, mem_image_of_mem f' (mem_univ v)⟩)
    fun huv heq ↦ hf'_val _ _ huv (congrArg Subtype.val (e.injective heq))
  let sings' : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ (Finset.univ.filter fun v ↦ c' v = i).card = 1
  have hsub_s : sings'.image (fun i ↦ (e.symm i).val) ⊆
      ((W.filter fun v ↦ m v = none).erase x).image fun y ↦ Sum.inr {y} := by
    intro z hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have hfeq : Finset.univ.filter (fun v ↦ f' v = (e.symm i).val) =
        Finset.univ.filter fun v ↦ c' v = i := by
      ext v; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ by
          change e ⟨f' v, _⟩ = i; apply e.symm.injective; exact Subtype.ext (by simpa using h),
        fun h ↦ by
          change e ⟨f' v, _⟩ = i at h; have := congrArg (fun j ↦ (e.symm j).val) h
          simpa using this⟩
    have h1 : (Finset.univ.filter fun v ↦ f' v = (e.symm i).val).card = 1 :=
      hfeq.symm ▸ (mem_filter.mp hi).2
    have hne_x : (e.symm i).val ≠ Sum.inr {x} := fun heq ↦ by
      have hux : u ≠ x := fun h ↦ (hW_iff x).mp hxW (h ▸ huI)
      have h2 : ({u, x} : Finset V) ⊆ Finset.univ.filter fun v ↦ f' v = Sum.inr {x} := by
        intro v hv; rcases mem_insert.mp hv with rfl | hvx
        · exact mem_filter.mpr ⟨mem_univ _, by simp [f']⟩
        · rw [mem_singleton.mp hvx]
          exact mem_filter.mpr ⟨mem_univ _, by simp [f', Function.update_of_ne hux.symm, hfx]⟩
      have := card_le_card h2; rw [card_pair hux, ← heq, h1] at this; omega
    obtain ⟨v, _, hvEq⟩ := mem_image.mp (hf'_sub (e.symm i).property)
    by_cases hvI : c₀ v ∈ I₃
    · have heqI : (e.symm i).val = Sum.inl (c₀ v) := by simpa [matchColor, hvI] using hvEq.symm
      have hsub3 : (Finset.univ.filter fun w ↦ c₀ w = c₀ v).erase u ⊆
          Finset.univ.filter fun w ↦ f' w = Sum.inl (c₀ v) := fun w hw ↦ by
        obtain ⟨hwu, hcw⟩ := mem_erase.mp hw
        exact mem_filter.mpr ⟨mem_univ w, by
          simp [f', Function.update_of_ne hwu, matchColor, (mem_filter.mp hcw).2, hvI]⟩
      have h3 : 3 ≤ (Finset.univ.filter fun w ↦ c₀ w = c₀ v).card := by
        rw [hI₃_def] at hvI; exact (mem_filter.mp hvI).2
      have hge2 : 2 ≤ ((Finset.univ.filter fun w ↦ c₀ w = c₀ v).erase u).card := by
        by_cases hu' : u ∈ Finset.univ.filter fun w ↦ c₀ w = c₀ v
        · rw [card_erase_of_mem hu']; omega
        · rw [erase_eq_of_notMem hu']; omega
      have := card_le_card hsub3; rw [← heqI, h1] at this; omega
    · have hvW := (hW_iff v).mpr hvI
      cases hmv : m v with
      | none =>
        have heqS : (e.symm i).val = Sum.inr {v} := by
          simpa [matchColor, hvI, matchClass, hmv] using hvEq.symm
        have hvx : v ≠ x := fun h ↦ hne_x (heqS.trans (by rw [h]))
        exact mem_image.mpr ⟨v, mem_erase.mpr ⟨hvx, mem_filter.mpr ⟨hvW, hmv⟩⟩, heqS.symm⟩
      | some w =>
        have heqE : (e.symm i).val = Sum.inr {v, w} := by
          simpa [matchColor, hvI, matchClass, hmv] using hvEq.symm
        have hvu : v ≠ u := fun h ↦ hvI (h ▸ huI)
        have hwI := (hW_iff w).mp (hm.1 v w hmv).2.1
        have hwu : w ≠ u := fun h ↦ hwI (h ▸ huI)
        have h2 : ({v, w} : Finset V) ⊆ Finset.univ.filter fun y ↦ f' y = Sum.inr {v, w} := by
          intro y hy; rcases mem_insert.mp hy with rfl | hyw
          · exact mem_filter.mpr ⟨mem_univ _,
              by simp [f', Function.update_of_ne hvu, matchColor, hvI, matchClass, hmv]⟩
          · rw [mem_singleton.mp hyw]
            exact mem_filter.mpr ⟨mem_univ _,
              by simp [f', Function.update_of_ne hwu, matchColor, hwI, matchClass,
                hm.2 v w hmv, pair_comm]⟩
        have := card_le_card h2
        rw [card_pair (Gᶜ.ne_of_adj (hm.1 v w hmv).2.2), ← heqE, h1] at this; omega
  have hle := (card_le_card hsub_s).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ h ↦ e.symm.injective (Subtype.ext h)),
    card_erase_of_mem (mem_filter.mpr ⟨hxW, hmx⟩)] at hle
  have hmin : unmatchedOn W m₀ ≤ sings'.card := hm₀_unm.symm ▸ hs₀_min c'
  have hpos_m : 1 ≤ unmatchedOn W m := by
    rw [unmatchedOn]; exact Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hxW, hmx⟩⟩
  rw [← unmatchedOn] at hle; omega

private lemma gallai_comp_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hnot_k1 : ¬ G.Colorable (k - 1)) (c₀ : G.Coloring (Fin k))
    {I₃ : Finset (Fin k)} (hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i)
    {W : Finset V} (hW_iff : ∀ v, v ∈ W ↔ c₀ v ∉ I₃) {m₀ : V → Option V}
    (hm₀_card : matchedOn W m₀ + 2 * I₃.card + 2 * unmatchedOn W m₀ = 2 * k)
    (hm₀_max : matchedOn W m₀ = maxMatchedOn Gᶜ W)
    {a : V} (haA : a ∈ geA Gᶜ W) (cQ : (G.induce ({a}ᶜ : Set V)).Coloring (Fin (k - 1)))
    {K : Finset V} (hK : K ∈ comps Gᶜ (geD Gᶜ W)) :
    let Qcls (j : Fin (k - 1)) : Finset V :=
      Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
    K.card + 1 ≤ 2 * ((Finset.univ.filter fun j : Fin (k - 1) ↦
      (Qcls j ∩ geD Gᶜ W).Nonempty).filter fun j ↦ (Qcls j ∩ K).Nonempty).card := by
  classical
  let D := geD Gᶜ W
  let Qcls (j : Fin (k - 1)) : Finset V := Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
  let JK : Finset (Fin (k - 1)) :=
    (Finset.univ.filter fun j : Fin (k - 1) ↦ (Qcls j ∩ D).Nonempty).filter fun j ↦
      (Qcls j ∩ K).Nonempty
  obtain ⟨hCbasic, _, _, _⟩ := comps_props Gᶜ D
  obtain ⟨x₀, hx₀K⟩ := (hCbasic K hK).1
  obtain ⟨_, mx, hmx, hmxmax, hmx0⟩ := mem_geD.mp ((hCbasic K hK).2.1 hx₀K)
  obtain ⟨_, htK⟩ := gallai_edmonds_tightness hmx hmxmax
  obtain ⟨_, _, huniq⟩ := htK K hK
  have hmx_stay : ∀ x ∈ K, ∀ y, mx x = some y → y ∈ K := fun x hxK y hxy ↦
    by_contra fun hyK ↦ by
      have h1 := huniq x ⟨hxK, Or.inr ⟨y, hxy, hyK⟩⟩
      have h2 := huniq x₀ ⟨hx₀K, Or.inl hmx0⟩
      rw [h1.trans h2.symm, hmx0] at hxy; cases hxy
  have hmx_unm : unmatchedOn K mx = 1 := by
    have hsub : K.filter (fun z ↦ mx z = none) = {x₀} := by
      ext z; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hzK, hmz⟩ ↦ (huniq z ⟨hzK, Or.inl hmz⟩).trans
          (huniq x₀ ⟨hx₀K, Or.inl hmx0⟩).symm,
        fun h ↦ ⟨h ▸ hx₀K, h ▸ hmx0⟩⟩
    rw [unmatchedOn, hsub, card_singleton]
  obtain ⟨hval_mx, hcard_mx⟩ := matchColor_props c₀ I₃ hI₃_ne W hW_iff hmx
  have hfx_k : (Finset.univ.image (matchColor c₀ I₃ mx)).card = k := by
    have := matchedOn_add_unmatchedOn W mx; have := matchedOn_add_unmatchedOn W m₀; omega
  let g : V → (Fin k ⊕ Finset V) ⊕ Fin (k - 1) := fun v ↦
    if hv : v ∈ K then
      Sum.inr (cQ ⟨v, fun h ↦ (mem_geA.mp haA).2.1 (h ▸ (hCbasic K hK).2.1 hv)⟩)
    else Sum.inl (matchColor c₀ I₃ mx v)
  have hg_val : ∀ u v, G.Adj u v → g u ≠ g v := fun u v huv ↦ by
    simp only [g]; split_ifs with hu hv hv
    · exact Sum.inr_injective.ne (cQ.valid huv)
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
    · exact Sum.inl_injective.ne (hval_mx u v huv)
  have hg_ge : k ≤ (Finset.univ.image g).card := by
    by_contra hlt'; exact hnot_k1 ((colorable_of_adj_ne g hg_val).mono (by omega))
  have hK_disj : Disjoint (K.image (matchColor c₀ I₃ mx))
      ((Finset.univ \ K).image (matchColor c₀ I₃ mx)) := by
    refine Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ ?_
    obtain ⟨u, huK, rfl⟩ := mem_image.mp hz1
    obtain ⟨v, hvNot, heq⟩ := mem_image.mp hz2
    have hvK := (mem_sdiff.mp hvNot).2
    have huI := (hW_iff u).mp (mem_geD.mp ((hCbasic K hK).2.1 huK)).1
    simp only [matchColor, huI, ↓reduceIte] at heq
    by_cases hvI : c₀ v ∈ I₃
    · simp [hvI] at heq
    · simp only [hvI, ↓reduceIte, Sum.inr.injEq] at heq
      have hv_mem : v ∈ matchClass mx u := by
        rw [← heq]; cases hmv : mx v <;> simp [matchClass, hmv]
      cases hmu : mx u with
      | none => simp only [matchClass, hmu, mem_singleton] at hv_mem; exact hvK (hv_mem ▸ huK)
      | some w =>
        simp only [matchClass, hmu, mem_insert, mem_singleton] at hv_mem
        exact hvK (hv_mem.elim (· ▸ huK) (· ▸ hmx_stay u huK w hmu))
  have hK_img : 2 * (K.image (matchColor c₀ I₃ mx)).card = K.card + 1 := by
    have heq : K.image (matchColor c₀ I₃ mx) = (K.image (matchClass mx)).image Sum.inr := by
      rw [image_image]; exact image_congr fun v hv ↦ by
        simp [matchColor, (hW_iff v).mp (mem_geD.mp ((hCbasic K hK).2.1 hv)).1]
    rw [heq, card_image_of_injective _ Sum.inr_injective,
      card_image_matchClass_mul_two hmx K hmx_stay]
    have := matchedOn_add_unmatchedOn K mx; omega
  have hg_sub : Finset.univ.image g ⊆
      ((Finset.univ \ K).image (matchColor c₀ I₃ mx)).image Sum.inl ∪ JK.image Sum.inr := by
    intro _ hz; obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    by_cases hv : v ∈ K
    · have hva : v ≠ a := fun h ↦ (mem_geA.mp haA).2.1 (h ▸ (hCbasic K hK).2.1 hv)
      refine mem_union_right _
        (mem_image.mpr ⟨cQ ⟨v, hva⟩, ?_, by simp only [g, dite_eq_left hv]⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, v, mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ v, hva, rfl⟩, (hCbasic K hK).2.1 hv⟩⟩,
        v, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v, hva, rfl⟩, hv⟩⟩
    · exact mem_union_left _ (mem_image.mpr ⟨matchColor c₀ I₃ mx v,
        mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ v, hv⟩), by simp only [g, dite_eq_right hv]⟩)
  have hle := (card_le_card hg_sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective] at hle
  have hfx_split : (K.image (matchColor c₀ I₃ mx)).card +
      ((Finset.univ \ K).image (matchColor c₀ I₃ mx)).card = k := by
    rw [← card_union_of_disjoint hK_disj, ← image_union, union_sdiff_of_subset (subset_univ K),
      hfx_k]
  change K.card + 1 ≤ 2 * JK.card; omega

private lemma gallai_partB_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hnot_k1 : ¬ G.Colorable (k - 1)) {W : Finset V} {m₀ : V → Option V}
    (hm₀ : IsMatchOn Gᶜ W m₀) (hm₀_max : matchedOn W m₀ = maxMatchedOn Gᶜ W)
    (hN_D : ∀ x ∈ geD Gᶜ W, ∀ v : V, Gᶜ.Adj x v → v ∈ geD Gᶜ W ∪ geA Gᶜ W)
    {a : V} (haA : a ∈ geA Gᶜ W) (cQ : (G.induce ({a}ᶜ : Set V)).Coloring (Fin (k - 1))) :
    let Qcls (j : Fin (k - 1)) : Finset V :=
      Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
    2 * k ≤ (geD Gᶜ W).card + (geA Gᶜ W).card + unmatchedOn W m₀ +
      2 * (Finset.univ.filter fun j : Fin (k - 1) ↦ ¬ (Qcls j ∩ geD Gᶜ W).Nonempty).card := by
  classical
  let D := geD Gᶜ W; let A := geA Gᶜ W
  let Qcls (j : Fin (k - 1)) : Finset V := Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
  let J₂ : Finset (Fin (k - 1)) := Finset.univ.filter fun j ↦ ¬ (Qcls j ∩ D).Nonempty
  obtain ⟨hA_m0, _⟩ := gallai_edmonds_tightness hm₀ hm₀_max
  have hDA_closed : ∀ x ∈ D ∪ A, ∀ y, m₀ x = some y → y ∈ D ∪ A := fun x hx y hxy ↦ by
    rcases mem_union.mp hx with hxD | hxA
    · exact hN_D x hxD y (hm₀.1 x y hxy).2.2
    · obtain ⟨v, hvD, hmv⟩ := hA_m0 x hxA
      rw [hxy] at hmv; cases hmv; exact mem_union_left _ hvD
  let h : V → Finset V ⊕ Fin (k - 1) := fun v ↦
    if hv : v ∈ D ∪ A then Sum.inl (matchClass m₀ v)
    else Sum.inr (cQ ⟨v, fun heq ↦ hv (heq ▸ mem_union_right _ haA)⟩)
  have hh_val : ∀ u v, G.Adj u v → h u ≠ h v := fun u v huv ↦ by
    simp only [h]; split_ifs with hu hv hv
    · exact Sum.inl_injective.ne (matchClass_ne_of_adj hm₀ huv)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact Sum.inr_injective.ne (cQ.valid huv)
  have hh_ge : k ≤ (Finset.univ.image h).card := by
    by_contra hlt'; exact hnot_k1 ((colorable_of_adj_ne h hh_val).mono (by omega))
  have hh_sub : Finset.univ.image h ⊆
      ((D ∪ A).image (matchClass m₀)).image Sum.inl ∪ J₂.image Sum.inr := by
    intro _ hz; obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    by_cases hv : v ∈ D ∪ A
    · exact mem_union_left _ (mem_image.mpr
        ⟨matchClass m₀ v, mem_image_of_mem _ hv, by simp only [h, dite_eq_left hv]⟩)
    · have hva : v ≠ a := fun heq ↦ hv (heq ▸ mem_union_right _ haA)
      refine mem_union_right _ (mem_image.mpr ⟨cQ ⟨v, hva⟩, ?_, by simp only [h, dite_eq_right hv]⟩)
      refine mem_filter.mpr ⟨mem_univ _, fun ⟨x, hx⟩ ↦ ?_⟩
      obtain ⟨hxQ, hxD⟩ := mem_inter.mp hx; obtain ⟨hxa, hcx⟩ := (mem_filter.mp hxQ).2
      have hxv : x ≠ v := fun heq ↦ hv (heq ▸ mem_union_left _ hxD)
      exact hv (hN_D x hxD v ⟨hxv, fun hadj ↦ cQ.valid
        (show (G.induce ({a}ᶜ : Set V)).Adj ⟨x, hxa⟩ ⟨v, hva⟩ from hadj) hcx⟩)
  have hDA_unm : unmatchedOn (D ∪ A) m₀ = unmatchedOn W m₀ := by
    rw [unmatchedOn, unmatchedOn]; congr 1; ext x; simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hx, hmx⟩ ↦ ⟨hx.elim (fun h ↦ (mem_geD.mp h).1) (fun h ↦ (mem_geA.mp h).1), hmx⟩,
      fun ⟨hxW, hmx⟩ ↦ ⟨Or.inl (mem_geD.mpr ⟨hxW, m₀, hm₀, hm₀_max, hmx⟩), hmx⟩⟩
  have hDA_disj : Disjoint D A :=
    Finset.disjoint_left.mpr fun _ hxD hxA ↦ (mem_geA.mp hxA).2.1 hxD
  have hle_h := (card_le_card hh_sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective] at hle_h
  have hDA_mc := card_image_matchClass_mul_two hm₀ (D ∪ A) hDA_closed
  have hDA_add := matchedOn_add_unmatchedOn (D ∪ A) m₀
  rw [card_union_of_disjoint hDA_disj] at hDA_add
  change 2 * k ≤ D.card + A.card + unmatchedOn W m₀ + 2 * J₂.card; omega

/-- **Gallai's Theorem (1963)** on vertex-critical graphs with connected complements: every finite
`k`-vertex-critical graph `G` whose complement `Gᶜ` is connected satisfies
`2 * k - 1 ≤ Fintype.card V`. -/
theorem IsVertexCritical.two_mul_sub_one_le_card_of_connected_compl [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hcrit : G.IsVertexCritical k) (hconn : Gᶜ.Connected) :
    2 * k - 1 ≤ Fintype.card V := by
  classical
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => have := hconn.nonempty; exact Nat.succ_le_of_lt Fintype.card_pos
    | succ m' =>
      set k := m' + 2
      by_contra hlt; push Not at hlt
      have hcol_k : G.Colorable k := chromaticNumber_le_iff_colorable.mp hcrit.1.le
      have hnot_k1 : ¬ G.Colorable (k - 1) := fun h ↦ by
        have hle := h.chromaticNumber_le; rw [hcrit.1] at hle
        have : k ≤ k - 1 := Nat.cast_le.mp hle; omega
      have hdel : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable (k - 1) := fun v ↦ by
        have hv := hcrit.2 v
        have hle : (G.induce ({v}ᶜ : Set V)).chromaticNumber ≤ ((k - 1 : ℕ) : ℕ∞) := by
          rcases ENat.ne_top_iff_exists.mp (ne_top_of_lt hv) with ⟨r, hr⟩
          rw [← hr] at hv ⊢
          exact Nat.cast_le.mpr (by have : r < k := Nat.cast_lt.mp hv; omega)
        exact chromaticNumber_le_iff_colorable.mp hle
      let cls (c : G.Coloring (Fin k)) (i : Fin k) : Finset V :=
        Finset.univ.filter fun v ↦ c v = i
      have hcls_ne : ∀ (c : G.Coloring (Fin k)) (i : Fin k), (cls c i).Nonempty := fun c i ↦ by
        by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
        have hsub : Finset.univ.image c ⊆ Finset.univ.erase i := fun _ hj ↦ by
          obtain ⟨v, _, rfl⟩ := mem_image.mp hj
          refine mem_erase.mpr ⟨fun heq ↦ ?_, mem_univ _⟩
          have : v ∈ cls c i := mem_filter.mpr ⟨mem_univ v, heq⟩
          rw [hne] at this; exact notMem_empty v this
        exact hnot_k1 ((colorable_of_adj_ne c fun _ _ h ↦ c.valid h).mono
          ((card_le_card hsub).trans (by simp [card_erase_of_mem])))
      let sings (c : G.Coloring (Fin k)) : Finset (Fin k) :=
        Finset.univ.filter fun i ↦ (cls c i).card = 1
      have hSex : ∃ s, ∃ c : G.Coloring (Fin k), (sings c).card = s := by
        obtain ⟨c⟩ := hcol_k; exact ⟨(sings c).card, c, rfl⟩
      let s₀ := Nat.find hSex
      obtain ⟨c₀, hc₀s⟩ := Nat.find_spec hSex
      have hs₀_min : ∀ c : G.Coloring (Fin k), s₀ ≤ (sings c).card := fun c ↦
        Nat.find_min' hSex ⟨c, rfl⟩
      have hs₀_ge2 : 2 ≤ s₀ := by
        have hsum : Fintype.card V = ∑ i : Fin k, (cls c₀ i).card := by
          simpa [cls] using card_eq_sum_card_fiberwise (f := c₀) (s := Finset.univ)
            (t := Finset.univ) fun _ _ ↦ mem_univ _
        have hlb : ∑ _i : Fin k, (2 : ℕ) ≤
            ∑ i : Fin k, ((cls c₀ i).card + if i ∈ sings c₀ then 1 else 0) :=
          sum_le_sum fun i _ ↦ by
            by_cases hi : i ∈ sings c₀
            · simp only [hi, ↓reduceIte]; have := (mem_filter.mp hi).2; omega
            · simp only [hi, ↓reduceIte]
              have hne1 : (cls c₀ i).card ≠ 1 := fun h ↦ hi (mem_filter.mpr ⟨mem_univ _, h⟩)
              have := (hcls_ne c₀ i).card_pos; omega
        rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter] at hlb
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_id] at hlb
        omega
      let I₃ : Finset (Fin k) := Finset.univ.filter fun i ↦ 3 ≤ (cls c₀ i).card
      let W : Finset V := Finset.univ.filter fun v ↦ c₀ v ∉ I₃
      have hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i := fun i _ ↦ by
        obtain ⟨v, hv⟩ := hcls_ne c₀ i; exact ⟨v, (mem_filter.mp hv).2⟩
      have hW_iff : ∀ v, v ∈ W ↔ c₀ v ∉ I₃ := fun v ↦ by simp [W]
      obtain ⟨m₀, hm₀, hm₀_unm_raw, hm₀_card, hm₀_max⟩ :=
        gallai_base_matching hnot_k1 c₀ (hcls_ne c₀) rfl hW_iff
      have hm₀_unm : unmatchedOn W m₀ = s₀ := hm₀_unm_raw.trans hc₀s
      let D := geD Gᶜ W; let A := geA Gᶜ W
      have hno_DU : ∀ x ∈ D, ∀ u, c₀ u ∈ I₃ → ¬ Gᶜ.Adj x u :=
        gallai_no_edge_D_to_large hnot_k1 c₀ (hcls_ne c₀)
          (fun c ↦ hc₀s.symm ▸ hs₀_min c) rfl hW_iff hm₀_unm_raw hm₀_card hm₀_max
      obtain ⟨_, hform⟩ := gallai_edmonds_structure A.card Gᶜ W rfl
      obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := comps_props Gᶜ D
      have hform' : W.card + A.card = maxMatchedOn Gᶜ W + (comps Gᶜ D).card := hform
      have hcD_eq : (comps Gᶜ D).card = s₀ + A.card := by
        have := matchedOn_add_unmatchedOn W m₀; omega
      have hN_D : ∀ x ∈ D, ∀ v : V, Gᶜ.Adj x v → v ∈ D ∪ A := fun x hxD v hadj ↦ by
        have hvW : v ∈ W := (hW_iff v).mpr fun h ↦ hno_DU x hxD v h hadj
        by_cases hvD : v ∈ D
        · exact mem_union_left _ hvD
        · exact mem_union_right _ (mem_geA.mpr ⟨hvW, hvD, x, hxD, hadj⟩)
      have hAne : A.Nonempty := by
        by_contra hAe; rw [not_nonempty_iff_eq_empty] at hAe
        obtain ⟨K₁, hK₁, K₂, hK₂, hK12⟩ := one_lt_card.mp
          (by rw [hcD_eq, hAe]; simp; omega : 1 < (comps Gᶜ D).card)
        obtain ⟨x₁, hx₁⟩ := (hCbasic K₁ hK₁).1; obtain ⟨x₂, hx₂⟩ := (hCbasic K₂ hK₂).1
        obtain ⟨p⟩ := hconn x₁ x₂
        have hstay : ∀ {u v : V} (q : Gᶜ.Walk u v), u ∈ K₁ → v ∈ K₁ := by
          intro u v q; induction q with
          | nil => exact id
          | @cons u w v huw q ih =>
            intro huK₁
            exact ih (hCclosed K₁ hK₁ u huK₁ w
              (by simpa [hAe] using hN_D u ((hCbasic K₁ hK₁).2.1 huK₁) w huw) huw)
        exact Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hK12) (hstay p hx₁) hx₂
      obtain ⟨a, haA⟩ := hAne; obtain ⟨cQ⟩ := hdel a
      let Qcls (j : Fin (k - 1)) : Finset V :=
        Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
      let J₁ : Finset (Fin (k - 1)) := Finset.univ.filter fun j ↦ (Qcls j ∩ D).Nonempty
      let J₂ : Finset (Fin (k - 1)) := Finset.univ.filter fun j ↦ ¬ (Qcls j ∩ D).Nonempty
      have hJsplit : J₁.card + J₂.card = k - 1 := by
        simpa [J₁, J₂] using card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (k - 1)))) (p := fun j ↦ (Qcls j ∩ D).Nonempty)
      let JK (K : Finset V) : Finset (Fin (k - 1)) := J₁.filter fun j ↦ (Qcls j ∩ K).Nonempty
      have hJK_disj : (comps Gᶜ D : Set (Finset V)).PairwiseDisjoint JK := by
        intro K₁ hK₁ K₂ hK₂ hne; refine Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦ ?_
        obtain ⟨u, hu⟩ := (mem_filter.mp hj₁).2; obtain ⟨v, hv⟩ := (mem_filter.mp hj₂).2
        obtain ⟨huQ, huK₁⟩ := mem_inter.mp hu; obtain ⟨hvQ, hvK₂⟩ := mem_inter.mp hv
        obtain ⟨hua, hcu⟩ := (mem_filter.mp huQ).2; obtain ⟨hva, hcv⟩ := (mem_filter.mp hvQ).2
        have huv : u ≠ v :=
          fun h ↦ Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne) huK₁ (h ▸ hvK₂)
        have hadj : Gᶜ.Adj u v := ⟨huv, fun hadj ↦ cQ.valid
          (show (G.induce ({a}ᶜ : Set V)).Adj ⟨u, hua⟩ ⟨v, hva⟩ from hadj) (hcu.trans hcv.symm)⟩
        exact Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne)
          (hCclosed K₁ hK₁ u huK₁ v ((hCbasic K₂ hK₂).2.1 hvK₂) hadj) hvK₂
      have hQ1_bound : D.card + (comps Gᶜ D).card ≤ 2 * J₁.card := by
        have hDsum : D.card = ∑ K ∈ comps Gᶜ D, K.card := by
          conv_lhs => rw [← hCun]
          exact card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ hCdisj hK₁ hK₂ hne
        have hsum1 : D.card + (comps Gᶜ D).card ≤ ∑ K ∈ comps Gᶜ D, 2 * (JK K).card := by
          rw [hDsum, show (comps Gᶜ D).card = ∑ _K ∈ comps Gᶜ D, 1 by simp, ← sum_add_distrib]
          exact sum_le_sum fun K hK ↦
            gallai_comp_bound hnot_k1 c₀ hI₃_ne hW_iff hm₀_card hm₀_max haA cQ hK
        have hsum2 : ∑ K ∈ comps Gᶜ D, (JK K).card ≤ J₁.card := by
          rw [← card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ hJK_disj hK₁ hK₂ hne]
          exact card_le_card (biUnion_subset.mpr fun K _ ↦ filter_subset _ _)
        rw [← mul_sum] at hsum1; omega
      have hPartB : 2 * k ≤ D.card + A.card + s₀ + 2 * J₂.card := by
        simpa [D, A, J₂, Qcls, hm₀_unm] using
          gallai_partB_bound hnot_k1 hm₀ hm₀_max hN_D haA cQ
      omega

/-- Cardinality (`Nat.card`) version of Gallai's Theorem for any `[Finite V]`. -/
theorem IsVertexCritical.two_mul_sub_one_le_natCard_of_connected_compl [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hcrit : G.IsVertexCritical k) (hconn : Gᶜ.Connected) :
    2 * k - 1 ≤ Nat.card V := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact hcrit.two_mul_sub_one_le_card_of_connected_compl hconn

/-- Sharpness witness for Gallai's Theorem: the `5`-cycle `C₅` is `3`-vertex-critical with
connected complement and achieves exact equality `2 * 3 - 1 = 5 = Fintype.card (Fin 5)`. -/
theorem isVertexCritical_connected_compl_sharp_cycleGraph_five :
    (cycleGraph 5).IsVertexCritical 3 ∧
      (cycleGraph 5)ᶜ.Connected ∧
      2 * 3 - 1 = Fintype.card (Fin 5) := by
  refine ⟨isVertexCritical_cycleGraph_five, ?_, by decide⟩
  have hreach : ∀ v : Fin 5, (cycleGraph 5)ᶜ.Reachable 0 v := by
    have h02 : (cycleGraph 5)ᶜ.Adj (0 : Fin 5) 2 := by decide
    have h03 : (cycleGraph 5)ᶜ.Adj (0 : Fin 5) 3 := by decide
    have h24 : (cycleGraph 5)ᶜ.Adj (2 : Fin 5) 4 := by decide
    have h31 : (cycleGraph 5)ᶜ.Adj (3 : Fin 5) 1 := by decide
    intro v; fin_cases v
    · exact Reachable.refl 0
    · exact (Adj.reachable h03).trans (Adj.reachable h31)
    · exact Adj.reachable h02
    · exact Adj.reachable h03
    · exact (Adj.reachable h02).trans (Adj.reachable h24)
  exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

end GallaiStehlik

end SimpleGraph
