/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.AttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.ShortBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.Neighbourhoods
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.EdgeBranch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The six branches of a knot appearance

Let a knot have antipaths of length one, so that its vertex set is the line graph of a bipartite
subdivision `H` of `K₄` with branch-vertices `c₁, c₂, c₃, c₄`. The edges `c₁c₂`, `c₂c₃`, `c₃c₄` and
`c₄c₁` of `H` carry the vertices `x₁, y₂, y₁, x₂` of the knot, and the branches from `c₁` to `c₃`
and from `c₂` to `c₄` carry the paths `P₁` and `P₂`. So a branch is determined by its ends. For each
of the six branches, this file reads off the path of `G` that carries it, its two ends, and the
neighbours of the ends in the rest of the knot.

## Main results

* `long_or_short_of_branch`: the six branches

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A track with two distinct ends has at least two vertices. -/
private theorem two_le_length_of_ends_ne {W : Type*} {H : SimpleGraph W} {q : List W} {u v : W}
    (h : IsTrackFrom H q u v) (huv : u ≠ v) : 2 ≤ q.length := by
  by_contra hc
  have h0 : 0 < q.length := by
    rcases q with _ | ⟨a, l⟩
    · exact absurd rfl h.1.1
    · simp
  have h1 : q.length = 1 := by omega
  have e0 : q[0]'h0 = u := track_head h h0
  have e1 : q[q.length - 1]'(by omega) = v :=
    track_getLast h h0
  apply huv
  rw [← e0, ← e1]
  exact (getElem_eq_of_index_eq q (by omega) _ _).symm

/-- The ends of a track with at least two vertices are distinct. -/
theorem ends_ne_of_two_le_length {W : Type*} {H : SimpleGraph W} {q : List W} {u v : W}
    (h : IsTrackFrom H q u v) (hlen : 2 ≤ q.length) : u ≠ v := by
  have h0 : 0 < q.length := by omega
  have e0 : q[0]'h0 = u := track_head h h0
  have e1 : q[q.length - 1]'(by omega) = v :=
    track_getLast h h0
  rw [← e0, ← e1]
  intro hc
  obtain ⟨⟨-, hnd, -⟩, -, -⟩ := h
  have := (List.Nodup.getElem_inj_iff hnd).mp hc
  omega

/-- Removing an element `a` from `{u, v, a}` leaves `{u, v}` when `a` is distinct from `u` and
`v`. -/
private theorem triple_sdiff_third {V : Type*} {u v a : V} (hau : a ≠ u) (hav : a ≠ v) :
    ({u, v, a} : Set V) \ {a} = {u, v} := by
  ext w
  constructor
  · rintro ⟨(rfl | rfl | rfl), hne⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd rfl hne]
  · rintro (rfl | rfl)
    exacts [⟨Or.inl rfl, hau.symm⟩, ⟨Or.inr (Or.inl rfl), hav.symm⟩]

/-- Removing `x` from `{x, u, a} ∪ {x, v, b}` leaves `{a, b, u, v}` when `x` is distinct from all
four vertices. -/
private theorem union_triple_sdiff_first {V : Type*} {x u v a b : V}
    (hxa : a ≠ x) (hxb : b ≠ x) (hxu : x ≠ u) (hxv : x ≠ v) :
    (({x, u, a} : Set V) ∪ {x, v, b}) \ {x} = {a, b, u, v} := by
  ext w
  constructor
  · rintro ⟨((rfl | rfl | rfl) | (rfl | rfl | rfl)), hne⟩
    exacts [absurd rfl hne, Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl, absurd rfl hne,
      Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inl rfl)]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨Or.inl (Or.inr (Or.inr rfl)), hxa⟩, ⟨Or.inr (Or.inr (Or.inr rfl)), hxb⟩,
      ⟨Or.inl (Or.inr (Or.inl rfl)), hxu.symm⟩, ⟨Or.inr (Or.inr (Or.inl rfl)), hxv.symm⟩]

/-- A triangle `{u, v, a}` intersects a path `P` solely in `{a}` when `a ∈ P` and `u, v ∉ P`. -/
private theorem inter_triple_path_eq {V : Type*} {u v a : V} {P : List V}
    (ha : a ∈ P) (hu : u ∉ P) (hv : v ∉ P) :
    ({u, v, a} : Set V) ∩ {w | w ∈ P} = {a} := by
  ext w
  constructor
  · rintro ⟨(rfl | rfl | rfl), hw⟩
    exacts [absurd hw hu, absurd hw hv, rfl]
  · rintro rfl
    exact ⟨Or.inr (Or.inr rfl), ha⟩

/-- The four `KnotLongBranch` packages for the two odd paths `P₁` and `P₂` of a short-antipath
knot. -/
private theorem knotLongBranch_packages {V : Type*}
    {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V}
    (hs : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂)
    (hodd₁ : Odd (pathLength P₁)) (hodd₂ : Odd (pathLength P₂))
    {K : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    {n : ℕ} {c₁ c₂ c₃ c₄ : Fin n} {N : Fin n → Set V}
    (hNc₁ : N c₁ = {x₁, x₂, a₁}) (hNc₂ : N c₂ = {x₁, y₂, a₂})
    (hNc₃ : N c₃ = {y₁, y₂, b₁}) (hNc₄ : N c₄ = {y₁, x₂, b₂}) :
    KnotLongBranch G P₁ a₁ b₁ K ({v | v ∈ P₂} ∪ {v | v ∈ Q₁} ∪ {v | v ∈ Q₂}) (N c₁) (N c₃) ∧
    KnotLongBranch G P₁ b₁ a₁ K ({v | v ∈ P₂} ∪ {v | v ∈ Q₁} ∪ {v | v ∈ Q₂}) (N c₃) (N c₁) ∧
    KnotLongBranch G P₂ a₂ b₂ K ({v | v ∈ P₁} ∪ {v | v ∈ Q₁} ∪ {v | v ∈ Q₂}) (N c₂) (N c₄) ∧
    KnotLongBranch G P₂ b₂ a₂ K ({v | v ∈ P₁} ∪ {v | v ∈ Q₁} ∪ {v | v ∈ Q₂}) (N c₄) (N c₂) := by
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := hs.disj
  have hcov₁ : K = {v : V | v ∈ P₁} ∪
      (({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) : Set V) := by
    rw [hK]; ext v; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hcov₂ : K = {v : V | v ∈ P₂} ∪
      (({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) : Set V) := by
    rw [hK]; ext v; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdis₁ : Disjoint ({v : V | v ∈ P₁} : Set V)
      (({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) : Set V) := by
    rw [Set.disjoint_left]; rintro v hv ((h | h) | h)
    exacts [d1 v hv h, d2 v hv h, d3 v hv h]
  have hdis₂ : Disjoint ({v : V | v ∈ P₂} : Set V)
      (({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) : Set V) := by
    rw [Set.disjoint_left]; rintro v hv ((h | h) | h)
    exacts [d1 v h hv, d4 v hv h, d5 v hv h]
  have hfa₁ : N c₁ \ {a₁} = {w ∈ (({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪
      {v : V | v ∈ Q₂}) : Set V) | G.Adj a₁ w} := by
    rw [hNc₁, hs.nbrs_a₁]
    exact triple_sdiff_third (hs.ne_p_q (Or.inl hs.a₁_mem) (Or.inl hs.x₁_mem))
      (hs.ne_p_q (Or.inl hs.a₁_mem) (Or.inr hs.x₂_mem))
  have hfb₁ : N c₃ \ {b₁} = {w ∈ (({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪
      {v : V | v ∈ Q₂}) : Set V) | G.Adj b₁ w} := by
    rw [hNc₃, hs.nbrs_b₁]
    exact triple_sdiff_third (hs.ne_p_q (Or.inl hs.b₁_mem) (Or.inl hs.y₁_mem))
      (hs.ne_p_q (Or.inl hs.b₁_mem) (Or.inr hs.y₂_mem))
  have hfa₂ : N c₂ \ {a₂} = {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪
      {v : V | v ∈ Q₂}) : Set V) | G.Adj a₂ w} := by
    rw [hNc₂, hs.nbrs_a₂]
    exact triple_sdiff_third (hs.ne_p_q (Or.inr hs.a₂_mem) (Or.inl hs.x₁_mem))
      (hs.ne_p_q (Or.inr hs.a₂_mem) (Or.inr hs.y₂_mem))
  have hfb₂ : N c₄ \ {b₂} = {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪
      {v : V | v ∈ Q₂}) : Set V) | G.Adj b₂ w} := by
    rw [hNc₄, hs.nbrs_b₂]
    exact triple_sdiff_third (hs.ne_p_q (Or.inr hs.b₂_mem) (Or.inl hs.y₁_mem))
      (hs.ne_p_q (Or.inr hs.b₂_mem) (Or.inr hs.x₂_mem))
  exact ⟨⟨hs.hP₁.1, hodd₁, hs.a₁_mem, hs.b₁_mem, hs.a₁_ne_b₁, hcov₁, hdis₁, hfa₁, hfb₁⟩,
    ⟨hs.hP₁.1, hodd₁, hs.b₁_mem, hs.a₁_mem, hs.a₁_ne_b₁.symm, hcov₁, hdis₁, hfb₁, hfa₁⟩,
    ⟨hs.hP₂.1, hodd₂, hs.a₂_mem, hs.b₂_mem, hs.a₂_ne_b₂, hcov₂, hdis₂, hfa₂, hfb₂⟩,
    ⟨hs.hP₂.1, hodd₂, hs.b₂_mem, hs.a₂_mem, hs.a₂_ne_b₂.symm, hcov₂, hdis₂, hfb₂, hfa₂⟩⟩

/-- The eight oriented `KnotShortBranch` packages for the four one-edge branches of a
short-antipath knot. -/
private theorem knotShortBranch_packages {V : Type*}
    {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V}
    (hs : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂)
    {K : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    {n : ℕ} {c₁ c₂ c₃ c₄ : Fin n} {N : Fin n → Set V}
    (hNc₁ : N c₁ = {x₁, x₂, a₁}) (hNc₂ : N c₂ = {x₁, y₂, a₂})
    (hNc₃ : N c₃ = {y₁, y₂, b₁}) (hNc₄ : N c₄ = {y₁, x₂, b₂}) :
    KnotShortBranch G x₁ y₁ K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q₂}) (N c₁) (N c₂) ∧
    KnotShortBranch G x₁ y₁ K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q₂}) (N c₂) (N c₁) ∧
    KnotShortBranch G y₂ x₂ K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q₁}) (N c₂) (N c₃) ∧
    KnotShortBranch G y₂ x₂ K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q₁}) (N c₃) (N c₂) ∧
    KnotShortBranch G y₁ x₁ K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q₂}) (N c₃) (N c₄) ∧
    KnotShortBranch G y₁ x₁ K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q₂}) (N c₄) (N c₃) ∧
    KnotShortBranch G x₂ y₂ K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q₁}) (N c₄) (N c₁) ∧
    KnotShortBranch G x₂ y₂ K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q₁}) (N c₁) (N c₄) := by
  obtain ⟨-, d2, d3, d4, d5, d6⟩ := hs.disj
  have hmemK : ∀ v : V, (v ∈ P₁ ∨ v ∈ P₂ ∨ v ∈ Q₁ ∨ v ∈ Q₂) → v ∈ K := by
    intro v hv; rw [hK]; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hSAsub : (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂}) : Set V) ⊆ K := by
    rintro v ((h | h) | h)
    exacts [hmemK v (Or.inl h), hmemK v (Or.inr (Or.inl h)),
      hmemK v (Or.inr (Or.inr (Or.inr h)))]
  have hSBsub : (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁}) : Set V) ⊆ K := by
    rintro v ((h | h) | h)
    exacts [hmemK v (Or.inl h), hmemK v (Or.inr (Or.inl h)),
      hmemK v (Or.inr (Or.inr (Or.inl h)))]
  have hx₁SA : x₁ ∉ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂}) : Set V) := by
    rintro ((h | h) | h); exacts [d2 x₁ h hs.x₁_mem, d4 x₁ h hs.x₁_mem, d6 x₁ hs.x₁_mem h]
  have hy₁SA : y₁ ∉ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂}) : Set V) := by
    rintro ((h | h) | h); exacts [d2 y₁ h hs.y₁_mem, d4 y₁ h hs.y₁_mem, d6 y₁ hs.y₁_mem h]
  have hx₂SB : x₂ ∉ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁}) : Set V) := by
    rintro ((h | h) | h); exacts [d3 x₂ h hs.x₂_mem, d5 x₂ h hs.x₂_mem, d6 x₂ h hs.x₂_mem]
  have hy₂SB : y₂ ∉ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁}) : Set V) := by
    rintro ((h | h) | h); exacts [d3 y₂ h hs.y₂_mem, d5 y₂ h hs.y₂_mem, d6 y₂ h hs.y₂_mem]
  have hn12 : (N c₁ ∪ N c₂) \ {x₁} = {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪
      {v : V | v ∈ Q₂}) : Set V) | G.Adj x₁ w} := by
    rw [hNc₁, hNc₂, hs.nbrs_x₁]
    exact union_triple_sdiff_first (hs.ne_p_q (Or.inl hs.a₁_mem) (Or.inl hs.x₁_mem))
      (hs.ne_p_q (Or.inr hs.a₂_mem) (Or.inl hs.x₁_mem))
      (hs.ne_q₁_q₂ hs.x₁_mem hs.x₂_mem) (hs.ne_q₁_q₂ hs.x₁_mem hs.y₂_mem)
  have hn23 : (N c₂ ∪ N c₃) \ {y₂} = {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪
      {v : V | v ∈ Q₁}) : Set V) | G.Adj y₂ w} := by
    rw [hNc₂, hNc₃, hs.nbrs_y₂, Set.union_comm]
    have h₁ : ({y₁, y₂, b₁} : Set V) = {y₂, y₁, b₁} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h₂ : ({x₁, y₂, a₂} : Set V) = {y₂, x₁, a₂} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h₃ : ({b₁, a₂, y₁, x₁} : Set V) = {b₁, a₂, x₁, y₁} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h₁, h₂, ← h₃]
    exact union_triple_sdiff_first (hs.ne_p_q (Or.inl hs.b₁_mem) (Or.inr hs.y₂_mem))
      (hs.ne_p_q (Or.inr hs.a₂_mem) (Or.inr hs.y₂_mem))
      (hs.ne_q₁_q₂ hs.y₁_mem hs.y₂_mem).symm (hs.ne_q₁_q₂ hs.x₁_mem hs.y₂_mem).symm
  have hn34 : (N c₃ ∪ N c₄) \ {y₁} = {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪
      {v : V | v ∈ Q₂}) : Set V) | G.Adj y₁ w} := by
    rw [hNc₃, hNc₄, hs.nbrs_y₁]
    have h₃ : ({b₁, b₂, y₂, x₂} : Set V) = {b₁, b₂, x₂, y₂} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← h₃]
    exact union_triple_sdiff_first (hs.ne_p_q (Or.inl hs.b₁_mem) (Or.inl hs.y₁_mem))
      (hs.ne_p_q (Or.inr hs.b₂_mem) (Or.inl hs.y₁_mem))
      (hs.ne_q₁_q₂ hs.y₁_mem hs.y₂_mem) (hs.ne_q₁_q₂ hs.y₁_mem hs.x₂_mem)
  have hn41 : (N c₄ ∪ N c₁) \ {x₂} = {w ∈ (({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪
      {v : V | v ∈ Q₁}) : Set V) | G.Adj x₂ w} := by
    rw [hNc₄, hNc₁, hs.nbrs_x₂, Set.union_comm]
    have h₁ : ({x₁, x₂, a₁} : Set V) = {x₂, x₁, a₁} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h₂ : ({y₁, x₂, b₂} : Set V) = {x₂, y₁, b₂} := by
      ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h₁, h₂]
    exact union_triple_sdiff_first (hs.ne_p_q (Or.inl hs.a₁_mem) (Or.inr hs.x₂_mem))
      (hs.ne_p_q (Or.inr hs.b₂_mem) (Or.inr hs.x₂_mem))
      (hs.ne_q₁_q₂ hs.x₁_mem hs.x₂_mem).symm (hs.ne_q₁_q₂ hs.y₁_mem hs.x₂_mem).symm
  exact ⟨⟨hs.x₁_ne_y₁, hx₁SA, hy₁SA, hmemK y₁ (Or.inr (Or.inr (Or.inl hs.y₁_mem))), hSAsub, hn12⟩,
    ⟨hs.x₁_ne_y₁, hx₁SA, hy₁SA, hmemK y₁ (Or.inr (Or.inr (Or.inl hs.y₁_mem))), hSAsub,
      by rw [Set.union_comm]; exact hn12⟩,
    ⟨hs.x₂_ne_y₂.symm, hy₂SB, hx₂SB, hmemK x₂ (Or.inr (Or.inr (Or.inr hs.x₂_mem))), hSBsub, hn23⟩,
    ⟨hs.x₂_ne_y₂.symm, hy₂SB, hx₂SB, hmemK x₂ (Or.inr (Or.inr (Or.inr hs.x₂_mem))), hSBsub,
      by rw [Set.union_comm]; exact hn23⟩,
    ⟨hs.x₁_ne_y₁.symm, hy₁SA, hx₁SA, hmemK x₁ (Or.inr (Or.inr (Or.inl hs.x₁_mem))), hSAsub, hn34⟩,
    ⟨hs.x₁_ne_y₁.symm, hy₁SA, hx₁SA, hmemK x₁ (Or.inr (Or.inr (Or.inl hs.x₁_mem))), hSAsub,
      by rw [Set.union_comm]; exact hn34⟩,
    ⟨hs.x₂_ne_y₂, hx₂SB, hy₂SB, hmemK y₂ (Or.inr (Or.inr (Or.inr hs.y₂_mem))), hSBsub, hn41⟩,
    ⟨hs.x₂_ne_y₂, hx₂SB, hy₂SB, hmemK y₂ (Or.inr (Or.inr (Or.inr hs.y₂_mem))), hSBsub,
      by rw [Set.union_comm]; exact hn41⟩⟩

/-- A one-edge branch in a `K₄`-subdivision carries a single vertex of `G` under the line-graph
isomorphism. -/
private lemma branch_support_eq_singleton {V : Type*} [Finite V] {n : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph (Fin n)} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    {q : List (Fin n)} {R : List V} {d₁ d₂ u v : Fin n} {w : V}
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H) (hdne : d₁ ≠ d₂)
    (hq : IsBranch H q) (hqt : IsTrackFrom H q d₁ d₂)
    (hRset : {x | x ∈ R} = {x | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (huv : H.Adj u v) (hw : ∃ he : s(u, v) ∈ H.edgeSet, (↑(phi ⟨s(u, v), he⟩) : V) = w)
    (hu : u ∈ branchVertices H) (hv : v ∈ branchVertices H)
    (hmatch : (d₁ = u ∧ d₂ = v) ∨ (d₁ = v ∧ d₂ = u)) : {v' : V | v' ∈ R} = {w} := by
  have := Fintype.ofFinite V
  obtain ⟨ι, T, hι, htrack, hlenT, hrev, hdisjint, hnew, hcover, hedges⟩ :=
    happ.isBipartiteSubdivision.1
  have hmatch' : (u = d₁ ∧ v = d₂) ∨ (u = d₂ ∧ v = d₁) := by
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  have heq := trackEdges_eq_of_same_ends hι htrack hlenT hrev hdisjint hnew hcover hedges
    (three_le_degree_of_three_connected (⊤ : SimpleGraph (Fin 4)) k4_three_connected)
    hq (two_le_length_of_ends_ne hqt hdne) hqt (isBranch_pair huv hu hv)
    (two_le_length_of_ends_ne (isTrackFrom_pair_of_adj huv) huv.ne)
    (isTrackFrom_pair_of_adj huv) hd₁ hd₂ hmatch'
  obtain ⟨he, hval⟩ := hw
  rw [hRset, heq, trackEdges_two_vertex_list]
  ext v'
  constructor
  · rintro ⟨e, he', hmem, rfl⟩
    simp only [Set.mem_singleton_iff] at hmem; subst hmem; exact hval
  · rintro rfl; exact ⟨s(u, v), he, rfl, hval.symm⟩

/-- Two branches of a `K₄`-subdivision with the same ends carry the same vertex set in `G`. -/
private lemma branch_support_eq_of_same_ends {V : Type*} [Finite V] {n : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph (Fin n)} {K : Set V}
    (phi : H.lineGraph ≃g G.induce K) (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    {q qa : List (Fin n)} {R Pl : List V} {d₁ d₂ u v : Fin n}
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H) (hdne : d₁ ≠ d₂)
    (hq : IsBranch H q) (hqt : IsTrackFrom H q d₁ d₂)
    (hRset : {x | x ∈ R} = {x | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (hba : IsBranch H qa) (hta : IsTrackFrom H qa u v)
    (hPl : {v' : V | v' ∈ Pl} = {v' : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges qa ∧ v' = (↑(phi ⟨e, he⟩) : V)})
    (hmatch : (d₁ = u ∧ d₂ = v) ∨ (d₁ = v ∧ d₂ = u)) : {v' : V | v' ∈ R} = {v' : V | v' ∈ Pl} := by
  have := Fintype.ofFinite V
  obtain ⟨ι, T, hι, htrack, hlenT, hrev, hdisjint, hnew, hcover, hedges⟩ :=
    happ.isBipartiteSubdivision.1
  have hmatch' : (u = d₁ ∧ v = d₂) ∨ (u = d₂ ∧ v = d₁) := by
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  have hune : u ≠ v := by rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hdne, hdne.symm]
  have heq := trackEdges_eq_of_same_ends hι htrack hlenT hrev hdisjint hnew hcover hedges
    (three_le_degree_of_three_connected (⊤ : SimpleGraph (Fin 4)) k4_three_connected)
    hq (two_le_length_of_ends_ne hqt hdne) hqt hba (two_le_length_of_ends_ne hta hune) hta
    hd₁ hd₂ hmatch'
  rw [hRset, heq, hPl]

/-- If `S ∩ {w} = {z}` and `w ∈ S`, then `z = w`. -/
private lemma eq_of_inter_singleton {V : Type*} {S T : Set V} {w z : V}
    (h1 : S ∩ T = {z}) (h2 : T = {w}) (hw : w ∈ S) : z = w := by
  have h3 : S ∩ T = {w} := by
    rw [h2]; ext t; exact ⟨fun ht => ht.2, fun ht => ⟨(Set.mem_singleton_iff.mp ht) ▸ hw, ht⟩⟩
  exact Set.singleton_eq_singleton_iff.mp (h1.symm.trans h3)

/-- Let the knot have antipaths of length one and paths of odd length. Let `q` be a branch of `H`
from `d₁` to `d₂`, carried by the path `R` of `G` whose ends `r₁` and `r₂` carry edges at `d₁` and
`d₂`. Then either `R` has the vertex set of `P₁` or `P₂`, with `r₁` and `r₂` the two ends of that
path, or `R` is a single vertex among `x₁, y₁, x₂, y₂`. In each case the conclusion also describes
the neighbours of the ends in the rest of the knot. -/
theorem long_or_short_of_branch {V : Type*} [Finite V]
    (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hlen₁ : pathLength Q₁ = 1) (hlen₂ : pathLength Q₂ = 1)
    (hodd₁ : Odd (pathLength P₁)) (hodd₂ : Odd (pathLength P₂))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary G H K phi P₁ P₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      c₁ c₂ c₃ c₄ N)
    (d₁ d₂ : Fin n) (q : List (Fin n)) (R : List V) (r₁ r₂ : V)
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hq : IsBranch H q) (hqt : IsTrackFrom H q d₁ d₂) (hR : IsPathList G R)
    (hRset : {x | x ∈ R} = {x | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (hR₁ : N d₁ ∩ {x | x ∈ R} = {r₁}) (hR₂ : N d₂ ∩ {x | x ∈ R} = {r₂}) :
    (∃ (a b : V) (P P' : List V),
      ((a, b, P, P') = (a₁, b₁, P₁, P₂) ∨ (a, b, P, P') = (b₁, a₁, P₁, P₂) ∨
        (a, b, P, P') = (a₂, b₂, P₂, P₁) ∨ (a, b, P, P') = (b₂, a₂, P₂, P₁)) ∧
      KnotLongBranch G P a b K ({v | v ∈ P'} ∪ {v | v ∈ Q₁} ∪ {v | v ∈ Q₂}) (N d₁) (N d₂) ∧
      {v | v ∈ R} = {v | v ∈ P} ∧ r₁ = a ∧ r₂ = b) ∨
    (∃ (x y : V) (Q' : List V),
      ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
        (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)) ∧
      KnotShortBranch G x y K ({v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q'}) (N d₁) (N d₂) ∧
      {v | v ∈ R} = {x} ∧ r₁ = x ∧ r₂ = x) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, h12, h23, h34, h41, hbv, hex12, hex23, hex34, hex41,
    hNc₁, hNc₂, hNc₃, hNc₄, ⟨qA, hqA, hqAt, hPA⟩, ⟨qB, hqB, hqBt, hPB⟩⟩ := hdict
  have hs : ShortAntipathKnot G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ :=
    ⟨hknot, hP₁, hP₂, hQ₁, hQ₂, hlen₁, hlen₂⟩
  have hdne : d₁ ≠ d₂ := ends_ne_of_two_le_length hqt (by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil R hR.ne_nil
    have hv' : v ∈ {v : V | v ∈ R} := hv; rw [hRset] at hv'
    obtain ⟨-, -, ⟨i, hi, -⟩, -⟩ := hv'; omega)
  have hcmem : ∀ z : Fin n, z ∈ branchVertices H → c₁ = z ∨ c₂ = z ∨ c₃ = z ∨ c₄ = z := by
    intro z hz
    rw [hbv] at hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  have hb₁ : c₁ ∈ branchVertices H := by rw [hbv]; exact Or.inl rfl
  have hb₂ : c₂ ∈ branchVertices H := by rw [hbv]; exact Or.inr (Or.inl rfl)
  have hb₃ : c₃ ∈ branchVertices H := by rw [hbv]; exact Or.inr (Or.inr (Or.inl rfl))
  have hb₄ : c₄ ∈ branchVertices H := by rw [hbv]; exact Or.inr (Or.inr (Or.inr rfl))
  have hsingleP : ∀ (u : Fin n) (w z : V) (Pl : List V), N u ∩ {v : V | v ∈ R} = {z} →
      {v : V | v ∈ R} = {v : V | v ∈ Pl} → N u ∩ {v : V | v ∈ Pl} = {w} → z = w :=
    fun _ _ _ _ h1 h2 h3 => Set.singleton_eq_singleton_iff.mp ((h2 ▸ h1).symm.trans h3)
  obtain ⟨-, d2, d3, d4, d5, -⟩ := hs.disj
  obtain ⟨LS1, LS2, LS3, LS4⟩ := knotLongBranch_packages hs hodd₁ hodd₂ hK hNc₁ hNc₂ hNc₃ hNc₄
  obtain ⟨SS12, SS21, SS23, SS32, SS34, SS43, SS41, SS14⟩ :=
    knotShortBranch_packages hs hK hNc₁ hNc₂ hNc₃ hNc₄
  have hiP₁a : N c₁ ∩ {v : V | v ∈ P₁} = {a₁} :=
    hNc₁ ▸ inter_triple_path_eq hs.a₁_mem (fun h => d2 _ h hs.x₁_mem) (fun h => d3 _ h hs.x₂_mem)
  have hiP₁b : N c₃ ∩ {v : V | v ∈ P₁} = {b₁} :=
    hNc₃ ▸ inter_triple_path_eq hs.b₁_mem (fun h => d2 _ h hs.y₁_mem) (fun h => d3 _ h hs.y₂_mem)
  have hiP₂a : N c₂ ∩ {v : V | v ∈ P₂} = {a₂} :=
    hNc₂ ▸ inter_triple_path_eq hs.a₂_mem (fun h => d4 _ h hs.x₁_mem) (fun h => d5 _ h hs.y₂_mem)
  have hiP₂b : N c₄ ∩ {v : V | v ∈ P₂} = {b₂} :=
    hNc₄ ▸ inter_triple_path_eq hs.b₂_mem (fun h => d4 _ h hs.y₁_mem) (fun h => d5 _ h hs.x₂_mem)
  rcases hcmem d₁ hd₁ with rfl | rfl | rfl | rfl <;>
    rcases hcmem d₂ hd₂ with rfl | rfl | rfl | rfl
  · exact absurd rfl hdne
  · have hRs := branch_support_eq_singleton phi happ hd₁ hd₂ hdne hq hqt hRset h12 hex12 hb₁ hb₂
      (Or.inl ⟨rfl, rfl⟩)
    exact Or.inr ⟨x₁, y₁, Q₂, Or.inl rfl, SS12, hRs,
      eq_of_inter_singleton hR₁ hRs (hNc₁ ▸ Or.inl rfl),
      eq_of_inter_singleton hR₂ hRs (hNc₂ ▸ Or.inl rfl)⟩
  · have hRs := branch_support_eq_of_same_ends phi happ hd₁ hd₂ hdne hq hqt hRset hqA hqAt hPA
      (Or.inl ⟨rfl, rfl⟩)
    exact Or.inl ⟨a₁, b₁, P₁, P₂, Or.inl rfl, LS1, hRs,
      hsingleP c₁ a₁ r₁ P₁ hR₁ hRs hiP₁a, hsingleP c₃ b₁ r₂ P₁ hR₂ hRs hiP₁b⟩
  · have hRs := branch_support_eq_singleton phi happ hd₁ hd₂ hdne hq hqt hRset h41 hex41 hb₄ hb₁
      (Or.inr ⟨rfl, rfl⟩)
    exact Or.inr ⟨x₂, y₂, Q₁, Or.inr (Or.inr (Or.inl rfl)), SS14, hRs,
      eq_of_inter_singleton hR₁ hRs (hNc₁ ▸ Or.inr (Or.inl rfl)),
      eq_of_inter_singleton hR₂ hRs (hNc₄ ▸ Or.inr (Or.inl rfl))⟩
  · have hRs := branch_support_eq_singleton phi happ hd₁ hd₂ hdne hq hqt hRset h12 hex12 hb₁ hb₂
      (Or.inr ⟨rfl, rfl⟩)
    exact Or.inr ⟨x₁, y₁, Q₂, Or.inl rfl, SS21, hRs,
      eq_of_inter_singleton hR₁ hRs (hNc₂ ▸ Or.inl rfl),
      eq_of_inter_singleton hR₂ hRs (hNc₁ ▸ Or.inl rfl)⟩
  · exact absurd rfl hdne
  · have hRs := branch_support_eq_singleton phi happ hd₁ hd₂ hdne hq hqt hRset h23 hex23 hb₂ hb₃
      (Or.inl ⟨rfl, rfl⟩)
    exact Or.inr ⟨y₂, x₂, Q₁, Or.inr (Or.inr (Or.inr rfl)), SS23, hRs,
      eq_of_inter_singleton hR₁ hRs (hNc₂ ▸ Or.inr (Or.inl rfl)),
      eq_of_inter_singleton hR₂ hRs (hNc₃ ▸ Or.inr (Or.inl rfl))⟩
  · have hRs := branch_support_eq_of_same_ends phi happ hd₁ hd₂ hdne hq hqt hRset hqB hqBt hPB
      (Or.inl ⟨rfl, rfl⟩)
    exact Or.inl ⟨a₂, b₂, P₂, P₁, Or.inr (Or.inr (Or.inl rfl)), LS3, hRs,
      hsingleP c₂ a₂ r₁ P₂ hR₁ hRs hiP₂a, hsingleP c₄ b₂ r₂ P₂ hR₂ hRs hiP₂b⟩
  · have hRs := branch_support_eq_of_same_ends phi happ hd₁ hd₂ hdne hq hqt hRset hqA hqAt hPA
      (Or.inr ⟨rfl, rfl⟩)
    exact Or.inl ⟨b₁, a₁, P₁, P₂, Or.inr (Or.inl rfl), LS2, hRs,
      hsingleP c₃ b₁ r₁ P₁ hR₁ hRs hiP₁b, hsingleP c₁ a₁ r₂ P₁ hR₂ hRs hiP₁a⟩
  · have hRs := branch_support_eq_singleton phi happ hd₁ hd₂ hdne hq hqt hRset h23 hex23 hb₂ hb₃
      (Or.inr ⟨rfl, rfl⟩)
    exact Or.inr ⟨y₂, x₂, Q₁, Or.inr (Or.inr (Or.inr rfl)), SS32, hRs,
      eq_of_inter_singleton hR₁ hRs (hNc₃ ▸ Or.inr (Or.inl rfl)),
      eq_of_inter_singleton hR₂ hRs (hNc₂ ▸ Or.inr (Or.inl rfl))⟩
  · exact absurd rfl hdne
  · have hRs := branch_support_eq_singleton phi happ hd₁ hd₂ hdne hq hqt hRset h34 hex34 hb₃ hb₄
      (Or.inl ⟨rfl, rfl⟩)
    exact Or.inr ⟨y₁, x₁, Q₂, Or.inr (Or.inl rfl), SS34, hRs,
      eq_of_inter_singleton hR₁ hRs (hNc₃ ▸ Or.inl rfl),
      eq_of_inter_singleton hR₂ hRs (hNc₄ ▸ Or.inl rfl)⟩
  · have hRs := branch_support_eq_singleton phi happ hd₁ hd₂ hdne hq hqt hRset h41 hex41 hb₄ hb₁
      (Or.inl ⟨rfl, rfl⟩)
    exact Or.inr ⟨x₂, y₂, Q₁, Or.inr (Or.inr (Or.inl rfl)), SS41, hRs,
      eq_of_inter_singleton hR₁ hRs (hNc₄ ▸ Or.inr (Or.inl rfl)),
      eq_of_inter_singleton hR₂ hRs (hNc₁ ▸ Or.inr (Or.inl rfl))⟩
  · have hRs := branch_support_eq_of_same_ends phi happ hd₁ hd₂ hdne hq hqt hRset hqB hqBt hPB
      (Or.inr ⟨rfl, rfl⟩)
    exact Or.inl ⟨b₂, a₂, P₂, P₁, Or.inr (Or.inr (Or.inr rfl)), LS4, hRs,
      hsingleP c₄ b₂ r₁ P₂ hR₁ hRs hiP₂b, hsingleP c₂ a₂ r₂ P₂ hR₂ hRs hiP₂a⟩
  · have hRs := branch_support_eq_singleton phi happ hd₁ hd₂ hdne hq hqt hRset h34 hex34 hb₃ hb₄
      (Or.inr ⟨rfl, rfl⟩)
    exact Or.inr ⟨y₁, x₁, Q₂, Or.inr (Or.inl rfl), SS43, hRs,
      eq_of_inter_singleton hR₁ hRs (hNc₄ ▸ Or.inl rfl),
      eq_of_inter_singleton hR₂ hRs (hNc₃ ▸ Or.inl rfl)⟩
  · exact absurd rfl hdne

end PaperLib.PerfectGraph
