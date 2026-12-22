module

public import PaperLib.Combinatorics.Hypergraph.IntersectingFivePartite

import Mathlib.Data.Set.Card.Arithmetic

/-!
# The Truncated Projective Plane `PG(2, 4)` (`τ = 4`)

This module constructs the truncated projective plane `PG(2, 4)` minus a point
(`Hypergraph.truncatedProjPlaneFour` on `Fin 5 × (Fin 2 × Fin 2)`), identifying `Fin 2 × Fin 2`
with the four-element field `𝔽₄ = 𝔽₂[ω]/(ω² + ω + 1)`. It shows that `truncatedProjPlaneFour` is
`5`-partite `5`-uniform (`Hypergraph.isPartite_truncatedProjPlaneFour`), intersecting
(`Hypergraph.intersecting_truncatedProjPlaneFour`), has matching number `1`, vertex-cover number
`4` (`Hypergraph.vertexCoverNum_truncatedProjPlaneFour`, witnessing sharpness of Tuza's `r = 5`
intersecting bound), and projected matching number `4` in every two-part projection `i ≠ j`. All
results are proved under standard Lean axioms.

## Main declarations

- `Hypergraph.truncatedProjPlaneFour`, `Hypergraph.truncatedProjPlaneFourParts`,
  `Hypergraph.truncatedProjPlaneFour_vertexSet`, `Hypergraph.truncatedProjPlaneFour_edgeSet`,
  `Hypergraph.mem_truncatedProjPlaneFour_edgeSet_iff`,
  `Hypergraph.truncatedProjPlaneFourParts_def`, `Hypergraph.truncatedProjPlaneFourParts_apply`:
  the `16`-edge, `20`-vertex truncated projective plane `PG(2, 4)` minus a point.
- `Hypergraph.isPartiteWith_truncatedProjPlaneFour`, `Hypergraph.isPartite_truncatedProjPlaneFour`,
  `Hypergraph.intersecting_truncatedProjPlaneFour`,
  `Hypergraph.matchingNum_truncatedProjPlaneFour`,
  `Hypergraph.vertexCoverNum_truncatedProjPlaneFour`,
  `Hypergraph.twoPartProj_matchingNum_truncatedProjPlaneFour`: `5`-partiteness, intersection,
  matching number `1`, vertex-cover number `4`, and projected matching number `4`.

## References

* Patrick White, *Tuza's Ryser-conjecture claim for four-partite hypergraphs with matching
  number two*, arXiv:2609.14281 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Hypergraph

section TruncatedProjPlaneFour

private def f4Add (x y : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (x.1 + y.1, x.2 + y.2)

private def f4Omega (x : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (x.2, x.1 + x.2)

private def f4OmegaSq (x : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (x.1 + x.2, x.1)

private def pg24Coord (i : Fin 5) (u v : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  match i with
  | 0 => u
  | 1 => v
  | 2 => f4Add u v
  | 3 => f4Add u (f4Omega v)
  | 4 => f4Add u (f4OmegaSq v)

private lemma f4Add_eq_zero_iff (x y : Fin 2 × Fin 2) : f4Add x y = (0, 0) ↔ x = y := by
  revert x y
  decide

private lemma f4Add_add_eq (x₁ y₁ x₂ y₂ : Fin 2 × Fin 2) :
    f4Add (f4Add x₁ y₁) (f4Add x₂ y₂) = f4Add (f4Add x₁ x₂) (f4Add y₁ y₂) := by
  revert x₁ y₁ x₂ y₂
  decide

private lemma f4Omega_add (x y : Fin 2 × Fin 2) :
    f4Omega (f4Add x y) = f4Add (f4Omega x) (f4Omega y) := by
  revert x y
  decide

private lemma f4OmegaSq_add (x y : Fin 2 × Fin 2) :
    f4OmegaSq (f4Add x y) = f4Add (f4OmegaSq x) (f4OmegaSq y) := by
  revert x y
  decide

private lemma f4Omega_f4OmegaSq (x : Fin 2 × Fin 2) : f4Omega (f4OmegaSq x) = x := by
  revert x
  decide

private lemma f4OmegaSq_f4Omega (x : Fin 2 × Fin 2) : f4OmegaSq (f4Omega x) = x := by
  revert x
  decide

private lemma f4Add_add_cancel (a b : Fin 2 × Fin 2) : f4Add (f4Add a b) a = b := by
  revert a b
  decide

private lemma f4_hit_coord (du dv : Fin 2 × Fin 2) :
    du = (0, 0) ∨ dv = (0, 0) ∨ f4Add du dv = (0, 0) ∨
      f4Add du (f4Omega dv) = (0, 0) ∨ f4Add du (f4OmegaSq dv) = (0, 0) := by
  revert du dv
  decide

private def pg24Edge (u v : Fin 2 × Fin 2) : Set (Fin 5 × (Fin 2 × Fin 2)) :=
  {(0, u), (1, v), (2, f4Add u v), (3, f4Add u (f4Omega v)), (4, f4Add u (f4OmegaSq v))}

/-- The truncated projective plane `PG(2, 4)` minus a point on `Fin 5 × (Fin 2 × Fin 2)`:
the `5`-partite `5`-uniform intersecting hypergraph with `16` hyperedges
`{(0, u), (1, v), (2, u + v), (3, u + ωv), (4, u + ω²v)}` over `𝔽₄`. -/
def truncatedProjPlaneFour : Hypergraph (Fin 5 × (Fin 2 × Fin 2)) where
  vertexSet := Set.univ
  edgeSet :=
    {e | ∃ u v : Fin 2 × Fin 2,
      e = {(0, u), (1, v), (2, (u.1 + v.1, u.2 + v.2)),
        (3, (u.1 + v.2, u.2 + (v.1 + v.2))),
        (4, (u.1 + (v.1 + v.2), u.2 + v.1))}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `truncatedProjPlaneFour` is `Set.univ`. -/
@[simp]
theorem truncatedProjPlaneFour_vertexSet : V(truncatedProjPlaneFour) = Set.univ := by rfl

/-- The hyperedge set of `truncatedProjPlaneFour`. -/
theorem truncatedProjPlaneFour_edgeSet :
    E(truncatedProjPlaneFour) =
      {e | ∃ u v : Fin 2 × Fin 2,
        e = {(0, u), (1, v), (2, (u.1 + v.1, u.2 + v.2)),
          (3, (u.1 + v.2, u.2 + (v.1 + v.2))),
          (4, (u.1 + (v.1 + v.2), u.2 + v.1))}} := by rfl

/-- Membership characterization for `E(truncatedProjPlaneFour)`. -/
theorem mem_truncatedProjPlaneFour_edgeSet_iff {e : Set (Fin 5 × (Fin 2 × Fin 2))} :
    e ∈ E(truncatedProjPlaneFour) ↔
      ∃ u v : Fin 2 × Fin 2,
        e = {(0, u), (1, v), (2, (u.1 + v.1, u.2 + v.2)),
          (3, (u.1 + v.2, u.2 + (v.1 + v.2))),
          (4, (u.1 + (v.1 + v.2), u.2 + v.1))} := by rfl

private lemma mem_pg24_edgeSet_iff {e : Set (Fin 5 × (Fin 2 × Fin 2))} :
    e ∈ E(truncatedProjPlaneFour) ↔ ∃ u v : Fin 2 × Fin 2, e = pg24Edge u v := by
  rfl

/-- The canonical `5`-partition `fun i ↦ {x : Fin 5 × (Fin 2 × Fin 2) | x.1 = i}` of
`truncatedProjPlaneFour`. -/
def truncatedProjPlaneFourParts : Fin 5 → Set (Fin 5 × (Fin 2 × Fin 2)) :=
  fun i ↦ {x | x.1 = i}

/-- Definitional unfolding of `Hypergraph.truncatedProjPlaneFourParts`. -/
lemma truncatedProjPlaneFourParts_def :
    truncatedProjPlaneFourParts = fun i : Fin 5 ↦ {x : Fin 5 × (Fin 2 × Fin 2) | x.1 = i} := by
  rfl

/-- Evaluation of `truncatedProjPlaneFourParts` at `i : Fin 5`. -/
@[simp]
theorem truncatedProjPlaneFourParts_apply (i : Fin 5) :
    truncatedProjPlaneFourParts i = {x : Fin 5 × (Fin 2 × Fin 2) | x.1 = i} := by rfl

/-- `truncatedProjPlaneFour` is `5`-partite with parts `truncatedProjPlaneFourParts`. -/
theorem isPartiteWith_truncatedProjPlaneFour :
    truncatedProjPlaneFour.IsPartiteWith truncatedProjPlaneFourParts := by
  rw [isPartiteWith_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨k, y⟩ hi hj
    simp only [truncatedProjPlaneFourParts_apply, Set.mem_ofPred_eq] at hi hj
    exact hij (hi.symm.trans hj)
  · ext ⟨i, y⟩
    simp
  · intro e he i
    rw [mem_pg24_edgeSet_iff] at he
    obtain ⟨u, v, rfl⟩ := he
    fin_cases i
    · refine ⟨(0, u), ⟨by simp [pg24Edge], by simp⟩, ?_⟩
      rintro ⟨k, y⟩ ⟨hy, hk⟩
      simp only [truncatedProjPlaneFourParts_apply, Set.mem_ofPred_eq] at hk
      subst hk
      simp_all [pg24Edge]
    · refine ⟨(1, v), ⟨by simp [pg24Edge], by simp⟩, ?_⟩
      rintro ⟨k, y⟩ ⟨hy, hk⟩
      simp only [truncatedProjPlaneFourParts_apply, Set.mem_ofPred_eq] at hk
      subst hk
      simp_all [pg24Edge]
    · refine ⟨(2, f4Add u v), ⟨by simp [pg24Edge], by simp⟩, ?_⟩
      rintro ⟨k, y⟩ ⟨hy, hk⟩
      simp only [truncatedProjPlaneFourParts_apply, Set.mem_ofPred_eq] at hk
      subst hk
      simp_all [pg24Edge]
    · refine ⟨(3, f4Add u (f4Omega v)), ⟨by simp [pg24Edge], by simp⟩, ?_⟩
      rintro ⟨k, y⟩ ⟨hy, hk⟩
      simp only [truncatedProjPlaneFourParts_apply, Set.mem_ofPred_eq] at hk
      subst hk
      simp_all [pg24Edge]
    · refine ⟨(4, f4Add u (f4OmegaSq v)), ⟨by simp [pg24Edge], by simp⟩, ?_⟩
      rintro ⟨k, y⟩ ⟨hy, hk⟩
      simp only [truncatedProjPlaneFourParts_apply, Set.mem_ofPred_eq] at hk
      subst hk
      simp_all [pg24Edge]

/-- `truncatedProjPlaneFour` is `5`-partite. -/
theorem isPartite_truncatedProjPlaneFour : truncatedProjPlaneFour.IsPartite 5 :=
  isPartiteWith_truncatedProjPlaneFour.isPartite

/-- Every two hyperedges of `truncatedProjPlaneFour` intersect. -/
theorem intersecting_truncatedProjPlaneFour : E(truncatedProjPlaneFour).Intersecting := by
  rw [Set.intersecting_iff_pairwise_not_disjoint]
  refine ⟨?_, ?_⟩
  · rintro e₁ he₁ e₂ he₂ -
    rw [mem_pg24_edgeSet_iff] at he₁ he₂
    obtain ⟨u₁, v₁, rfl⟩ := he₁
    obtain ⟨u₂, v₂, rfl⟩ := he₂
    have hhit := f4_hit_coord (f4Add u₁ u₂) (f4Add v₁ v₂)
    rw [Set.not_disjoint_iff]
    rcases hhit with h0 | h1 | h2 | h3 | h4
    · rw [f4Add_eq_zero_iff] at h0
      exact ⟨(0, u₁), by simp [pg24Edge], by simp [pg24Edge, h0]⟩
    · rw [f4Add_eq_zero_iff] at h1
      exact ⟨(1, v₁), by simp [pg24Edge], by simp [pg24Edge, h1]⟩
    · rw [← f4Add_add_eq, f4Add_eq_zero_iff] at h2
      exact ⟨(2, f4Add u₁ v₁), by simp [pg24Edge], by simp [pg24Edge, h2]⟩
    · rw [f4Omega_add, ← f4Add_add_eq, f4Add_eq_zero_iff] at h3
      exact ⟨(3, f4Add u₁ (f4Omega v₁)), by simp [pg24Edge], by simp [pg24Edge, h3]⟩
    · rw [f4OmegaSq_add, ← f4Add_add_eq, f4Add_eq_zero_iff] at h4
      exact ⟨(4, f4Add u₁ (f4OmegaSq v₁)), by simp [pg24Edge], by simp [pg24Edge, h4]⟩
  · intro hbot
    have hmem : pg24Edge (0, 0) (0, 0) ∈ E(truncatedProjPlaneFour) :=
      mem_pg24_edgeSet_iff.mpr ⟨(0, 0), (0, 0), rfl⟩
    rw [hbot, Set.mem_singleton_iff] at hmem
    exact (Set.insert_nonempty _ _).ne_empty hmem

/-- The extended matching number of `truncatedProjPlaneFour` is `1`. -/
@[simp]
theorem matchingNum_truncatedProjPlaneFour : truncatedProjPlaneFour.matchingNum = 1 := by
  refine le_antisymm (matchingNum_le_one_of_intersecting intersecting_truncatedProjPlaneFour) ?_
  have hM : truncatedProjPlaneFour.IsMatching {pg24Edge (0, 0) (0, 0)} :=
    ⟨Set.singleton_subset_iff.mpr (mem_pg24_edgeSet_iff.mpr ⟨(0, 0), (0, 0), rfl⟩),
      Set.pairwise_singleton _ _⟩
  simpa using hM.encard_le_matchingNum

private def badV4 (u : Fin 2 × Fin 2) (p : Fin 5 × (Fin 2 × Fin 2)) : Fin 2 × Fin 2 :=
  match p.1 with
  | 0 => (0, 0)
  | 1 => p.2
  | 2 => f4Add p.2 u
  | 3 => f4OmegaSq (f4Add p.2 u)
  | 4 => f4Omega (f4Add p.2 u)

private lemma not_mem_pg24_edge_of_avoid (a b c : Fin 5 × (Fin 2 × Fin 2)) :
    ∃ u v : Fin 2 × Fin 2, a ∉ pg24Edge u v ∧ b ∉ pg24Edge u v ∧ c ∉ pg24Edge u v := by
  classical
  let U : Finset (Fin 2 × Fin 2) :=
    (if a.1 = 0 then {a.2} else ∅) ∪ (if b.1 = 0 then {b.2} else ∅) ∪
      (if c.1 = 0 then {c.2} else ∅)
  have hUcard : U.card < (Finset.univ : Finset (Fin 2 × Fin 2)).card := by
    have h1 : (if a.1 = 0 then ({a.2} : Finset (Fin 2 × Fin 2)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if b.1 = 0 then ({b.2} : Finset (Fin 2 × Fin 2)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h3 : (if c.1 = 0 then ({c.2} : Finset (Fin 2 × Fin 2)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hU : U.card ≤ 3 :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)
    simpa using hU.trans_lt (by decide : 3 < 4)
  obtain ⟨u, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hUcard
  let Vu : Finset (Fin 2 × Fin 2) :=
    (if a.1 ≠ 0 then {badV4 u a} else ∅) ∪ (if b.1 ≠ 0 then {badV4 u b} else ∅) ∪
      (if c.1 ≠ 0 then {badV4 u c} else ∅)
  have hVcard : Vu.card < (Finset.univ : Finset (Fin 2 × Fin 2)).card := by
    have h1 : (if a.1 ≠ 0 then ({badV4 u a} : Finset (Fin 2 × Fin 2)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if b.1 ≠ 0 then ({badV4 u b} : Finset (Fin 2 × Fin 2)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h3 : (if c.1 ≠ 0 then ({badV4 u c} : Finset (Fin 2 × Fin 2)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hV : Vu.card ≤ 3 :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)) h3)
    simpa using hV.trans_lt (by decide : 3 < 4)
  obtain ⟨v, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hVcard
  have huv_avoid : ∀ (p : Fin 5 × (Fin 2 × Fin 2)),
      (p.1 = 0 → u ≠ p.2) → (p.1 ≠ 0 → v ≠ badV4 u p) → p ∉ pg24Edge u v := by
    rintro ⟨i, y⟩ hp0 hp1 hmem
    simp only [pg24Edge, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp0 rfl rfl
    · exact hp1 (by decide : (1 : Fin 5) ≠ 0) (by simp [badV4])
    · exact hp1 (by decide : (2 : Fin 5) ≠ 0) (by simp [badV4, f4Add_add_cancel])
    · exact hp1 (by decide : (3 : Fin 5) ≠ 0)
        (by simp [badV4, f4Add_add_cancel, f4OmegaSq_f4Omega])
    · exact hp1 (by decide : (4 : Fin 5) ≠ 0)
        (by simp [badV4, f4Add_add_cancel, f4Omega_f4OmegaSq])
  refine ⟨u, v, huv_avoid a ?_ ?_, huv_avoid b ?_ ?_, huv_avoid c ?_ ?_⟩
  · intro ha0 ha2; apply hu.2; simp [U, ha0, ha2]
  · intro ha0 hva; apply hv.2; simp [Vu, ha0, hva]
  · intro hb0 hb2; apply hu.2; simp [U, hb0, hb2]
  · intro hb0 hvb; apply hv.2; simp [Vu, hb0, hvb]
  · intro hc0 hc2; apply hu.2; simp [U, hc0, hc2]
  · intro hc0 hvc; apply hv.2; simp [Vu, hc0, hvc]

/-- The extended vertex-cover number of `truncatedProjPlaneFour` is `4` (witnessing sharpness of
Tuza's intersecting `5`-partite theorem). -/
@[simp]
theorem vertexCoverNum_truncatedProjPlaneFour :
    truncatedProjPlaneFour.vertexCoverNum = 4 := by
  refine le_antisymm ?_ ?_
  · exact isPartite_truncatedProjPlaneFour.vertexCoverNum_le_four_of_intersecting
      (Set.toFinite _) intersecting_truncatedProjPlaneFour
  · refine le_sInf fun _ ⟨T, hT, hm⟩ ↦ hm ▸ ?_
    by_contra! hlt
    have hTle : T.encard ≤ 3 := Order.le_of_lt_add_one (show T.encard < (3 : ℕ∞) + 1 from hlt)
    have hTfin : T.Finite := Set.finite_of_encard_le_coe hTle
    have hTtriple : ∃ a b c : Fin 5 × (Fin 2 × Fin 2), T ⊆ {a, b, c} := by
      have hcard : hTfin.toFinset.card ≤ 3 := by
        have h' := hTle
        rw [hTfin.encard_eq_coe_toFinset_card] at h'
        exact Nat.cast_le.mp h'
      match hc : hTfin.toFinset.card with
      | 0 =>
        refine ⟨(0, (0, 0)), (0, (0, 0)), (0, (0, 0)), fun x hx ↦ ?_⟩
        have hx' := (Set.Finite.mem_toFinset hTfin).mpr hx
        rw [Finset.card_eq_zero.mp hc] at hx'
        exact absurd hx' (Finset.notMem_empty _)
      | 1 =>
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        refine ⟨a, a, a, fun x hx ↦ ?_⟩
        have hx' := (Set.Finite.mem_toFinset hTfin).mpr hx
        rw [ha, Finset.mem_singleton] at hx'
        simp [hx']
      | 2 =>
        obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hc
        refine ⟨a, b, b, fun x hx ↦ ?_⟩
        have hx' := (Set.Finite.mem_toFinset hTfin).mpr hx
        rw [hab, Finset.mem_insert, Finset.mem_singleton] at hx'
        simpa using hx'
      | 3 =>
        obtain ⟨a, b, c, -, -, -, habc⟩ := Finset.card_eq_three.mp hc
        refine ⟨a, b, c, fun x hx ↦ ?_⟩
        have hx' := (Set.Finite.mem_toFinset hTfin).mpr hx
        rw [habc] at hx'
        simpa using hx'
      | _ + 4 => omega
    obtain ⟨a, b, c, hTabc⟩ := hTtriple
    obtain ⟨u, v, hauv, hbuv, hcuv⟩ := not_mem_pg24_edge_of_avoid a b c
    obtain ⟨x, hxe, hxT⟩ := hT _ (mem_pg24_edgeSet_iff.mpr ⟨u, v, rfl⟩)
    rcases hTabc hxT with rfl | rfl | rfl
    · exact hauv hxe
    · exact hbuv hxe
    · exact hcuv hxe

private def pg24ProjPair (i j : Fin 5) (t : Fin 2 × Fin 2) : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (t, t)
  else if i ≠ 1 ∧ j ≠ 1 then (t, (0, 0))
  else ((0, 0), t)

private lemma pg24Coord_projPair_inj (i j : Fin 5) (hij : i ≠ j) :
    Function.Injective (fun t ↦ pg24Coord i (pg24ProjPair i j t).1 (pg24ProjPair i j t).2) ∧
    Function.Injective (fun t ↦ pg24Coord j (pg24ProjPair i j t).1 (pg24ProjPair i j t).2) := by
  dsimp only [Function.Injective]
  revert i j hij
  decide

/-- Every two-part projection of `truncatedProjPlaneFour` onto distinct parts `i ≠ j` has
extended matching number `4`. -/
theorem twoPartProj_matchingNum_truncatedProjPlaneFour {i j : Fin 5} (hij : i ≠ j) :
    (truncatedProjPlaneFour.twoPartProj truncatedProjPlaneFourParts i j).matchingNum = 4 := by
  let B := truncatedProjPlaneFour.twoPartProj truncatedProjPlaneFourParts i j
  have hBp : B.IsPartite 2 := isPartiteWith_truncatedProjPlaneFour.twoPartProj_isPartite hij
  have hpart_card : ∀ k : Fin 5, (truncatedProjPlaneFourParts k).encard = 4 := fun k ↦ by
    have hrange : Set.range (fun y : Fin 2 × Fin 2 ↦ (k, y)) = truncatedProjPlaneFourParts k := by
      ext ⟨a, y⟩
      simp [eq_comm]
    have hinj : Function.Injective (fun y : Fin 2 × Fin 2 ↦ (k, y)) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).2
    rw [← hrange, ← Set.image_univ, hinj.encard_image]
    simp
  have hle : B.matchingNum ≤ 4 := by
    have hmul : (2 : ℕ∞) * B.matchingNum ≤ V(B).encard := hBp.mul_matchingNum_le_encard_vertexSet
    have hV8 : V(B).encard ≤ 8 := by
      rw [show V(B) = truncatedProjPlaneFourParts i ∪ truncatedProjPlaneFourParts j from
        twoPartProj_vertexSet _ _ _ _]
      calc (truncatedProjPlaneFourParts i ∪ truncatedProjPlaneFourParts j).encard
          ≤ (truncatedProjPlaneFourParts i).encard +
              (truncatedProjPlaneFourParts j).encard := Set.encard_union_le _ _
        _ = 4 + 4 := by rw [hpart_card i, hpart_card j]
        _ = 8 := rfl
    have h2le8 : (2 : ℕ∞) * B.matchingNum ≤ 8 := hmul.trans hV8
    have hfin : B.matchingNum < ⊤ := matchingNum_lt_top (Set.toFinite _)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    rw [← hm] at h2le8 ⊢
    norm_cast at h2le8 ⊢
    omega
  have hge : 4 ≤ B.matchingNum := by
    let u : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun t ↦ (pg24ProjPair i j t).1
    let v : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun t ↦ (pg24ProjPair i j t).2
    let b : Fin 2 × Fin 2 → Set (Fin 5 × (Fin 2 × Fin 2)) := fun t ↦
      pg24Edge (u t) (v t) ∩ (truncatedProjPlaneFourParts i ∪ truncatedProjPlaneFourParts j)
    have hmem : ∀ t : Fin 2 × Fin 2, b t ∈ E(B) := fun t ↦
      mem_twoPartProj_edgeSet_iff.mpr
        ⟨pg24Edge (u t) (v t), mem_pg24_edgeSet_iff.mpr ⟨u t, v t, rfl⟩, rfl⟩
    have hcoord_mem : ∀ (t : Fin 2 × Fin 2) (k : Fin 5),
        (k, pg24Coord k (u t) (v t)) ∈ pg24Edge (u t) (v t) := fun t k ↦ by
      fin_cases k <;> simp [pg24Coord, pg24Edge]
    have hmem_coord : ∀ (t : Fin 2 × Fin 2) (x : Fin 5 × (Fin 2 × Fin 2)),
        x ∈ b t → (x.1 = i ∨ x.1 = j) ∧ x.2 = pg24Coord x.1 (u t) (v t) := fun t ⟨k, y⟩ hx ↦ by
      simp only [b, pg24Edge, Set.mem_inter_iff, Set.mem_union, truncatedProjPlaneFourParts_apply,
        Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      refine ⟨hx.2, ?_⟩
      rcases hx.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    obtain ⟨hi_inj, hj_inj⟩ := pg24Coord_projPair_inj i j hij
    have hdisj : ∀ {s t : Fin 2 × Fin 2}, s ≠ t → Disjoint (b s) (b t) := fun {s t} hst ↦ by
      rw [Set.disjoint_left]
      intro x hxs hxt
      obtain ⟨hk, hxs'⟩ := hmem_coord s x hxs
      obtain ⟨-, hxt'⟩ := hmem_coord t x hxt
      have heq : pg24Coord x.1 (u s) (v s) = pg24Coord x.1 (u t) (v t) := hxs'.symm.trans hxt'
      rcases hk with hxi | hxj
      · rw [hxi] at heq; exact hst (hi_inj heq)
      · rw [hxj] at heq; exact hst (hj_inj heq)
    have hbinj : Function.Injective b := fun s t heq ↦ by
      by_contra hst
      have hx : (i, pg24Coord i (u s) (v s)) ∈ b s := ⟨hcoord_mem s i, Or.inl (by simp)⟩
      exact Set.disjoint_left.mp (hdisj hst) hx (heq ▸ hx)
    have hM : B.IsMatching (Set.range b) :=
      ⟨by rintro _ ⟨t, rfl⟩; exact hmem t,
        by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne; exact hdisj (fun h ↦ hne (congrArg b h))⟩
    have hcard4 : (Set.range b).encard = 4 := by
      rw [← Set.image_univ, hbinj.encard_image]
      simp
    exact hcard4 ▸ hM.encard_le_matchingNum
  exact le_antisymm hle hge

end TruncatedProjPlaneFour

end Hypergraph
