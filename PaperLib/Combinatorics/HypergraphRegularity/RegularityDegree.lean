module

public import PaperLib.Combinatorics.HypergraphRegularity.BlowUp
public import Mathlib.Combinatorics.Hall.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Regularity Degree Bounds, Distance-Independent Sets, and Buffer Construction

This module collects (under standard Lean axioms) combinatorial and numerical primitives used in the
proof of the
Komlós–Sárközy–Szemerédi Blow-Up Lemma with target restrictions:

1. **Super-regularity degree bounds**: `SimpleGraph.IsSuperRegular.card_bad_neighbors_lt` and
   `SimpleGraph.IsSuperRegular.card_union_bad_neighbors_le` bound the number of vertices in one side
   of an `(ε, δ)`-super-regular pair that fail to have `(δ - ε)`-relative degree into a large subset
   (or a finite family of large subsets) of the other side.
2. **Graph distance balls and greedy independent buffers**: `SimpleGraph.closedBall2`,
   `SimpleGraph.closedBall3`, `SimpleGraph.exists_dist3_subset`, and
   `SimpleGraph.exists_buffer_family` construct distance-3 subsets and distance-4 buffer families
   separated from a restricted set `S`.
3. **Numerical and sequential-shrinking inequalities**: rational exponential decay
   (`bernoulli_decay_two_thirds`, `sq_div_le_three_halves_pow`) and first-bad-step extraction
   (`exists_first_bad_step_finset`) for adaptive sequential filtering.
4. **Complete-between Hall embedding and exact-fiber padding**:
   `SimpleGraph.exists_copy_restricted_of_complete_hall` and
   `SimpleGraph.exists_exact_fiber_padding`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Super-Regularity Degree Bounds -/

section RegularityDegree

variable {α : Type*} [DecidableEq α] [Fintype α]
variable {G : SimpleGraph α} [DecidableRel G.Adj] {ε δ : ℝ} {s t : Finset α}

private lemma card_interedges_eq_sum_deg (A B : Finset α) :
    #(G.interedges A B) = ∑ a ∈ A, #(G.neighborFinset a ∩ B) := by
  have hbi : G.interedges A B = A.biUnion fun a ↦
      (G.neighborFinset a ∩ B).map ⟨(a, ·), Prod.mk_right_injective a⟩ := by
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_biUnion, mem_map, mem_inter, mem_neighborFinset,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    exact ⟨fun ⟨ha, hb, hadj⟩ ↦ ⟨a, ha, b, ⟨hadj, hb⟩, rfl, rfl⟩,
      fun ⟨_, ha', _, ⟨hadj, hb'⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨ha', hb', hadj⟩⟩
  rw [hbi, card_biUnion]
  · exact sum_congr rfl fun _ _ ↦ card_map _
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_map.1 hx₁ with ⟨_, _, rfl⟩
    rcases mem_map.1 hx₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

/-- In an `(ε, δ)`-super-regular pair `(s, t)`, for any subset `t' ⊆ t` of size at least
`#t * ε`, strictly fewer than `#s * ε` vertices in `s` have fewer than `(δ - ε) * #t'` neighbors
in `t'`. -/
theorem IsSuperRegular.card_bad_neighbors_lt (h : G.IsSuperRegular ε δ s t)
    (hs : s.Nonempty) (ht : t.Nonempty) {t' : Finset α} (ht' : t' ⊆ t)
    (hcard : (#t : ℝ) * ε ≤ (#t' : ℝ)) :
    (#(s.filter fun a ↦ (#(G.neighborFinset a ∩ t') : ℝ) < (δ - ε) * (#t' : ℝ)) : ℝ) <
      (#s : ℝ) * ε := by
  let bad := s.filter fun a ↦ (#(G.neighborFinset a ∩ t') : ℝ) < (δ - ε) * (#t' : ℝ)
  by_contra hge
  push Not at hge
  have hε : 0 < ε := h.pos
  have hbad_pos : (0 : ℝ) < (#bad : ℝ) :=
    (mul_pos (Nat.cast_pos.2 hs.card_pos) hε).trans_le hge
  have ht'_pos : (0 : ℝ) < (#t' : ℝ) :=
    (mul_pos (Nat.cast_pos.2 ht.card_pos) hε).trans_le hcard
  have hbad_ne : bad.Nonempty := card_pos.1 (Nat.cast_pos.1 hbad_pos)
  have hunif := h.isUniform (filter_subset _ _) ht' hge hcard
  have hdens : δ ≤ (G.edgeDensity s t : ℝ) := h.le_edgeDensity hs ht
  have hdens_gt : δ - ε < (G.edgeDensity bad t' : ℝ) := by
    have hlow := (abs_lt.1 hunif).1
    linarith
  have hsum_lt : (#(G.interedges bad t') : ℝ) < (#bad : ℝ) * ((δ - ε) * (#t' : ℝ)) := by
    rw [card_interedges_eq_sum_deg]
    push_cast
    calc
      ∑ a ∈ bad, (#(G.neighborFinset a ∩ t') : ℝ)
          < ∑ _a ∈ bad, (δ - ε) * (#t' : ℝ) :=
        sum_lt_sum_of_nonempty hbad_ne fun a ha ↦ (mem_filter.1 ha).2
      _ = (#bad : ℝ) * ((δ - ε) * (#t' : ℝ)) := by rw [sum_const, nsmul_eq_mul]
  have hdens_lt : (G.edgeDensity bad t' : ℝ) < δ - ε := by
    rw [edgeDensity_def]
    push_cast
    rw [div_lt_iff₀ (mul_pos hbad_pos ht'_pos)]
    linarith
  linarith

/-- Union bound over a finite family of large target subsets in super-regular neighbors of `s`:
the number of vertices in `s` that fail `(δ - ε)`-relative degree into at least one target
`f y ⊆ t y` is at most `#Y * (#s * ε)`. -/
theorem card_union_bad_neighbors_le {ι : Type*} (Y : Finset ι)
    (t f : ι → Finset α) (hs : s.Nonempty)
    (hsr : ∀ y ∈ Y, G.IsSuperRegular ε δ s (t y))
    (ht : ∀ y ∈ Y, (t y).Nonempty)
    (hf : ∀ y ∈ Y, f y ⊆ t y)
    (hcard : ∀ y ∈ Y, (#(t y) : ℝ) * ε ≤ (#(f y) : ℝ)) :
    (#(s.filter fun a ↦ ∃ y ∈ Y, (#(G.neighborFinset a ∩ f y) : ℝ) < (δ - ε) * (#(f y) : ℝ)) : ℝ)
      ≤ (#Y : ℝ) * ((#s : ℝ) * ε) := by
  have hsub : (s.filter fun a ↦ ∃ y ∈ Y,
        (#(G.neighborFinset a ∩ f y) : ℝ) < (δ - ε) * (#(f y) : ℝ)) ⊆
      Y.biUnion fun y ↦
        s.filter fun a ↦ (#(G.neighborFinset a ∩ f y) : ℝ) < (δ - ε) * (#(f y) : ℝ) := by
    intro a ha
    rcases mem_filter.1 ha with ⟨has, y, hyY, hlt⟩
    exact mem_biUnion.2 ⟨y, hyY, mem_filter.2 ⟨has, hlt⟩⟩
  calc
    (#(s.filter fun a ↦ ∃ y ∈ Y,
          (#(G.neighborFinset a ∩ f y) : ℝ) < (δ - ε) * (#(f y) : ℝ)) : ℝ)
        ≤ (#(Y.biUnion fun y ↦ s.filter fun a ↦
            (#(G.neighborFinset a ∩ f y) : ℝ) < (δ - ε) * (#(f y) : ℝ)) : ℝ) := by
          exact_mod_cast card_le_card hsub
    _ ≤ ∑ y ∈ Y, (#(s.filter fun a ↦
          (#(G.neighborFinset a ∩ f y) : ℝ) < (δ - ε) * (#(f y) : ℝ)) : ℝ) := by
          exact_mod_cast card_biUnion_le
    _ ≤ ∑ _y ∈ Y, (#s : ℝ) * ε :=
          sum_le_sum fun y hy ↦
            ((hsr y hy).card_bad_neighbors_lt hs (ht y hy) (hf y hy) (hcard y hy)).le
    _ = (#Y : ℝ) * ((#s : ℝ) * ε) := by rw [sum_const, nsmul_eq_mul]

end RegularityDegree

/-! ### Section 2: Distance Balls and Greedy Distance-Independent Sets -/

section DistanceBalls

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The closed ball of radius `2` around `u` in `H`: `u`, its neighbors, and vertices at distance
`2` from `u`. -/
def closedBall2 (H : SimpleGraph β) [DecidableRel H.Adj] (u : β) : Finset β :=
  insert u (H.neighborFinset u ∪ (H.neighborFinset u).biUnion fun w ↦ H.neighborFinset w)

/-- The closed ball of radius `3` around `u` in `H`: vertices at graph distance at most `3` from
`u`. -/
def closedBall3 (H : SimpleGraph β) [DecidableRel H.Adj] (u : β) : Finset β :=
  H.closedBall2 u ∪ (H.closedBall2 u).biUnion fun w ↦ H.neighborFinset w

/-- Membership characterization for `SimpleGraph.closedBall2`. -/
@[simp]
theorem mem_closedBall2_iff {H : SimpleGraph β} [DecidableRel H.Adj] {u v : β} :
    v ∈ H.closedBall2 u ↔ v = u ∨ H.Adj u v ∨ ∃ w, H.Adj u w ∧ H.Adj w v := by
  simp only [closedBall2, mem_insert, mem_union, mem_biUnion, mem_neighborFinset]

/-- Membership characterization for `SimpleGraph.closedBall3`. -/
@[simp]
theorem mem_closedBall3_iff {H : SimpleGraph β} [DecidableRel H.Adj] {u v : β} :
    v ∈ H.closedBall3 u ↔
      v ∈ H.closedBall2 u ∨ ∃ w ∈ H.closedBall2 u, H.Adj w v := by
  simp only [closedBall3, mem_union, mem_biUnion, mem_neighborFinset]

/-- Symmetry of `SimpleGraph.closedBall2`. -/
theorem mem_closedBall2_comm {H : SimpleGraph β} [DecidableRel H.Adj] {u v : β} :
    v ∈ H.closedBall2 u ↔ u ∈ H.closedBall2 v := by
  simp only [mem_closedBall2_iff]
  constructor
  · rintro (rfl | h | ⟨w, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨w, h2.symm, h1.symm⟩)
  · rintro (rfl | h | ⟨w, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨w, h2.symm, h1.symm⟩)

/-- Symmetry of `SimpleGraph.closedBall3`. -/
theorem mem_closedBall3_comm {H : SimpleGraph β} [DecidableRel H.Adj] {u v : β} :
    v ∈ H.closedBall3 u ↔ u ∈ H.closedBall3 v := by
  have hfwd : ∀ a b : β, b ∈ H.closedBall3 a → a ∈ H.closedBall3 b := by
    intro a b hb
    rw [mem_closedBall3_iff] at hb ⊢
    rcases hb with h2 | ⟨w, hw2, hwb⟩
    · exact Or.inl (mem_closedBall2_comm.1 h2)
    · rw [mem_closedBall2_iff] at hw2
      rcases hw2 with rfl | haw | ⟨x, hax, hxw⟩
      · exact Or.inl (mem_closedBall2_iff.2 (Or.inr (Or.inl hwb.symm)))
      · exact Or.inl (mem_closedBall2_iff.2 (Or.inr (Or.inr ⟨w, hwb.symm, haw.symm⟩)))
      · exact Or.inr ⟨x, mem_closedBall2_iff.2 (Or.inr (Or.inr ⟨w, hwb.symm, hxw.symm⟩)),
          hax.symm⟩
  exact ⟨hfwd u v, hfwd v u⟩

/-- Cardinality upper bound for `SimpleGraph.closedBall2` under maximum degree `Δ`. -/
theorem card_closedBall2_le {H : SimpleGraph β} [DecidableRel H.Adj] {Δ : ℕ}
    (hΔ : ∀ w : β, H.degree w ≤ Δ) (u : β) :
    #(H.closedBall2 u) ≤ (Δ + 1) ^ 2 := by
  have h1 : #(H.closedBall2 u) ≤
      (#(H.neighborFinset u) +
        #((H.neighborFinset u).biUnion fun w ↦ H.neighborFinset w)) + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
  have h2 : #((H.neighborFinset u).biUnion fun w ↦ H.neighborFinset w) ≤
      #(H.neighborFinset u) * Δ := by
    calc
      #((H.neighborFinset u).biUnion fun w ↦ H.neighborFinset w)
          ≤ ∑ w ∈ H.neighborFinset u, #(H.neighborFinset w) := card_biUnion_le
      _ ≤ ∑ _w ∈ H.neighborFinset u, Δ := sum_le_sum fun w _ ↦ hΔ w
      _ = #(H.neighborFinset u) * Δ := by rw [sum_const, smul_eq_mul]
  have hdu : #(H.neighborFinset u) ≤ Δ := hΔ u
  nlinarith

/-- Cardinality upper bound for `SimpleGraph.closedBall3` under maximum degree `Δ`. -/
theorem card_closedBall3_le {H : SimpleGraph β} [DecidableRel H.Adj] {Δ : ℕ}
    (hΔ : ∀ w : β, H.degree w ≤ Δ) (u : β) :
    #(H.closedBall3 u) ≤ (Δ + 1) ^ 3 := by
  have h1 : #(H.closedBall3 u) ≤
      #(H.closedBall2 u) + #((H.closedBall2 u).biUnion fun w ↦ H.neighborFinset w) :=
    card_union_le _ _
  have h2 : #((H.closedBall2 u).biUnion fun w ↦ H.neighborFinset w) ≤
      #(H.closedBall2 u) * Δ := by
    calc
      #((H.closedBall2 u).biUnion fun w ↦ H.neighborFinset w)
          ≤ ∑ w ∈ H.closedBall2 u, #(H.neighborFinset w) := card_biUnion_le
      _ ≤ ∑ _w ∈ H.closedBall2 u, Δ := sum_le_sum fun w _ ↦ hΔ w
      _ = #(H.closedBall2 u) * Δ := by rw [sum_const, smul_eq_mul]
  have hb2 := card_closedBall2_le hΔ u
  nlinarith

/-- Vertices outside `closedBall2` are distinct, non-adjacent, and have disjoint neighborhoods. -/
theorem disjoint_neighbors_of_notMem_closedBall2 {H : SimpleGraph β} [DecidableRel H.Adj]
    {u v : β} (h : v ∉ H.closedBall2 u) :
    u ≠ v ∧ ¬ H.Adj u v ∧ Disjoint (H.neighborFinset u) (H.neighborFinset v) := by
  rw [mem_closedBall2_iff] at h
  push Not at h
  refine ⟨h.1.symm, h.2.1, ?_⟩
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact h.2.2 w ((mem_neighborFinset H u w).1 hwu) ((mem_neighborFinset H v w).1 hwv).symm

/-- Vertices outside `closedBall3` also have no edges between their neighborhoods. -/
theorem not_adj_neighbors_of_notMem_closedBall3 {H : SimpleGraph β} [DecidableRel H.Adj]
    {u v : β} (h : v ∉ H.closedBall3 u) :
    v ∉ H.closedBall2 u ∧
      ∀ w₁ ∈ H.neighborFinset u, ∀ w₂ ∈ H.neighborFinset v, ¬ H.Adj w₁ w₂ := by
  rw [mem_closedBall3_iff] at h
  push Not at h
  refine ⟨h.1, fun w₁ hw₁ w₂ hw₂ hadj ↦ ?_⟩
  have hw₂_in : w₂ ∈ H.closedBall2 u :=
    mem_closedBall2_iff.2 (Or.inr (Or.inr ⟨w₁, (mem_neighborFinset H u w₁).1 hw₁, hadj⟩))
  exact h.2 w₂ hw₂_in ((mem_neighborFinset H v w₂).1 hw₂).symm

/-- Greedy extraction of a distance-`3` separated subset of size `x` from `A` whenever
`x * (Δ + 1) ^ 2 ≤ #A`. -/
theorem exists_dist3_subset {H : SimpleGraph β} [DecidableRel H.Adj] {Δ : ℕ}
    (hΔ : ∀ w : β, H.degree w ≤ Δ) (A : Finset β) (x : ℕ)
    (hx : x * (Δ + 1) ^ 2 ≤ #A) :
    ∃ X ⊆ A, #X = x ∧ ∀ u ∈ X, ∀ v ∈ X, u ≠ v → v ∉ H.closedBall2 u := by
  induction x with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    have hk : k * (Δ + 1) ^ 2 ≤ #A := by nlinarith
    obtain ⟨X, hXA, hXk, hXsep⟩ := ih hk
    let forb := X.biUnion H.closedBall2
    have hforb : #forb ≤ k * (Δ + 1) ^ 2 := by
      calc
        #forb ≤ ∑ u ∈ X, #(H.closedBall2 u) := card_biUnion_le
        _ ≤ ∑ _u ∈ X, (Δ + 1) ^ 2 := sum_le_sum fun u _ ↦ card_closedBall2_le hΔ u
        _ = k * (Δ + 1) ^ 2 := by rw [sum_const, smul_eq_mul, hXk]
    have hpos : 0 < (Δ + 1) ^ 2 := by positivity
    have hlt : #forb < #A := by nlinarith
    have hne : (A \ forb).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro hemp
      have hsub := sdiff_eq_empty_iff_subset.1 hemp
      have := card_le_card hsub
      omega
    obtain ⟨z, hz⟩ := hne
    rcases mem_sdiff.1 hz with ⟨hzA, hzforb⟩
    have hzX : z ∉ X := fun h ↦
      hzforb (mem_biUnion.2 ⟨z, h, mem_closedBall2_iff.2 (Or.inl rfl)⟩)
    refine ⟨insert z X, insert_subset hzA hXA, by rw [card_insert_of_notMem hzX, hXk], ?_⟩
    intro u hu v hv huv
    rcases mem_insert.1 hu with rfl | huX <;> rcases mem_insert.1 hv with rfl | hvX
    · exact absurd rfl huv
    · intro hvz
      exact hzforb (mem_biUnion.2 ⟨v, hvX, mem_closedBall2_comm.1 hvz⟩)
    · intro hzu
      exact hzforb (mem_biUnion.2 ⟨u, huX, hzu⟩)
    · exact hXsep u huX v hvX huv

private lemma exists_buffer_step {H : SimpleGraph β} [DecidableRel H.Adj] {Δ : ℕ}
    (hΔ : ∀ w : β, H.degree w ≤ Δ) (W : Finset β) (S B : Finset β) (t : ℕ)
    (hcap : #S * (Δ + 1) ^ 2 + (#B + t) * (Δ + 1) ^ 3 ≤ #W)
    (hBsepS : ∀ b ∈ B, ∀ s ∈ S, b ∉ H.closedBall2 s)
    (hBsepB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₂ ∉ H.closedBall3 b₁) :
    ∃ B' : Finset β, B ⊆ B' ∧ B' \ B ⊆ W ∧ #(B' \ B) = t ∧
      (∀ b ∈ B', ∀ s ∈ S, b ∉ H.closedBall2 s) ∧
      (∀ b₁ ∈ B', ∀ b₂ ∈ B', b₁ ≠ b₂ → b₂ ∉ H.closedBall3 b₁) := by
  induction t generalizing B with
  | zero => exact ⟨B, Subset.rfl, by simp, by simp, hBsepS, hBsepB⟩
  | succ k ih =>
    let forb := S.biUnion H.closedBall2 ∪ B.biUnion H.closedBall3
    have hforbS : #(S.biUnion H.closedBall2) ≤ #S * (Δ + 1) ^ 2 :=
      card_biUnion_le.trans <| (sum_le_sum fun s _ ↦ card_closedBall2_le hΔ s).trans <| by
        rw [sum_const, smul_eq_mul]
    have hforbB : #(B.biUnion H.closedBall3) ≤ #B * (Δ + 1) ^ 3 :=
      card_biUnion_le.trans <| (sum_le_sum fun b _ ↦ card_closedBall3_le hΔ b).trans <| by
        rw [sum_const, smul_eq_mul]
    have hforb_lt : #forb < #W := by
      have hu := card_union_le (S.biUnion H.closedBall2) (B.biUnion H.closedBall3)
      have hpos3 : 0 < (Δ + 1) ^ 3 := by positivity
      nlinarith
    have hne : (W \ forb).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro hemp
      have := card_le_card (sdiff_eq_empty_iff_subset.1 hemp)
      omega
    obtain ⟨z, hz⟩ := hne
    rcases mem_sdiff.1 hz with ⟨hzW, hzforb⟩
    have hzS : ∀ s ∈ S, z ∉ H.closedBall2 s := fun s hs hz2 ↦
      hzforb (mem_union_left _ (mem_biUnion.2 ⟨s, hs, hz2⟩))
    have hzB : ∀ b ∈ B, z ∉ H.closedBall3 b := fun b hb hz3 ↦
      hzforb (mem_union_right _ (mem_biUnion.2 ⟨b, hb, hz3⟩))
    have hzNotB : z ∉ B := fun h ↦
      hzB z h (mem_closedBall3_iff.2 (Or.inl (mem_closedBall2_iff.2 (Or.inl rfl))))
    have hcap' : #S * (Δ + 1) ^ 2 + (#(insert z B) + k) * (Δ + 1) ^ 3 ≤ #W := by
      rw [card_insert_of_notMem hzNotB]; nlinarith
    have hsepS' : ∀ b ∈ insert z B, ∀ s ∈ S, b ∉ H.closedBall2 s := fun b hb s hs ↦ by
      rcases mem_insert.1 hb with rfl | hbB
      · exact hzS s hs
      · exact hBsepS b hbB s hs
    have hsepB' : ∀ b₁ ∈ insert z B, ∀ b₂ ∈ insert z B, b₁ ≠ b₂ → b₂ ∉ H.closedBall3 b₁ := by
      intro b₁ hb₁ b₂ hb₂ hne
      rcases mem_insert.1 hb₁ with rfl | h1 <;> rcases mem_insert.1 hb₂ with rfl | h2
      · exact absurd rfl hne
      · intro h3; exact hzB b₂ h2 (mem_closedBall3_comm.1 h3)
      · exact hzB b₁ h1
      · exact hBsepB b₁ h1 b₂ h2 hne
    obtain ⟨B', hsub', hdiffW', hcard', hsepS'', hsepB''⟩ := ih (insert z B) hcap' hsepS' hsepB'
    have hBsub : B ⊆ B' := (subset_insert z B).trans hsub'
    have hzB' : z ∈ B' := hsub' (mem_insert_self z B)
    have hdiff_eq : B' \ B = insert z (B' \ insert z B) := by
      ext u
      simp only [mem_sdiff, mem_insert, not_or]
      constructor
      · rintro ⟨huB', huB⟩
        by_cases huz : u = z
        · exact Or.inl huz
        · exact Or.inr ⟨huB', huz, huB⟩
      · rintro (rfl | ⟨huB', _, huB⟩)
        · exact ⟨hzB', hzNotB⟩
        · exact ⟨huB', huB⟩
    have hzNotDiff : z ∉ B' \ insert z B := by simp
    refine ⟨B', hBsub, ?_, ?_, hsepS'', hsepB''⟩
    · rw [hdiff_eq]; exact insert_subset hzW hdiffW'
    · rw [hdiff_eq, card_insert_of_notMem hzNotDiff, hcard']

/-- Greedy construction of a distance-`4` separated buffer set `B` spanning pairwise-disjoint
clusters `W : Fin r → Finset β` with exact prescribed sizes `#(B ∩ W i) = m i`, separated at
distance at least `3` from `S`. -/
theorem exists_buffer_family {r Δ : ℕ} {H : SimpleGraph β} [DecidableRel H.Adj]
    (hΔ : ∀ w : β, H.degree w ≤ Δ)
    (W : Fin r → Finset β) (hWdisj : ∀ i j : Fin r, i ≠ j → Disjoint (W i) (W j))
    (S : Finset β) (m : Fin r → ℕ)
    (hcap : ∀ i : Fin r, #S * (Δ + 1) ^ 2 + (∑ j : Fin r, m j) * (Δ + 1) ^ 3 ≤ #(W i)) :
    ∃ B : Finset β,
      B ⊆ univ.biUnion W ∧
      (∀ i : Fin r, #(B ∩ W i) = m i) ∧
      (∀ b ∈ B, ∀ s ∈ S, b ∉ H.closedBall2 s) ∧
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₂ ∉ H.closedBall3 b₁) := by
  suffices h : ∀ k : ℕ, k ≤ r →
      ∃ B : Finset β,
        (∀ b ∈ B, ∃ i : Fin r, i.val < k ∧ b ∈ W i) ∧
        (∀ i : Fin r, i.val < k → #(B ∩ W i) = m i) ∧
        (∀ b ∈ B, ∀ s ∈ S, b ∉ H.closedBall2 s) ∧
        (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₂ ∉ H.closedBall3 b₁) by
    obtain ⟨B, hBW, hBm, hBS, hBB⟩ := h r le_rfl
    refine ⟨B, fun b hb ↦ ?_, fun i ↦ hBm i i.isLt, hBS, hBB⟩
    rcases hBW b hb with ⟨i, _, hbi⟩
    exact mem_biUnion.2 ⟨i, mem_univ i, hbi⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨∅, fun _ h ↦ absurd h (notMem_empty _), fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      by simp, by simp⟩
  | succ k ih =>
    obtain ⟨B, hBW, hBm, hBS, hBB⟩ := ih (by omega)
    let i₀ : Fin r := ⟨k, hk⟩
    have hB_card : #B = ∑ i ∈ univ.filter (fun j : Fin r ↦ j.val < k), m i := by
      have hdecomp : B = (univ.filter (fun j : Fin r ↦ j.val < k)).biUnion (fun j ↦ B ∩ W j) := by
        ext b
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_inter]
        exact ⟨fun hb ↦ let ⟨j, hj, hbj⟩ := hBW b hb; ⟨j, hj, hb, hbj⟩,
          fun ⟨_, _, hb, _⟩ ↦ hb⟩
      conv_lhs => rw [hdecomp]
      rw [card_biUnion]
      · exact sum_congr rfl fun j hj ↦ hBm j (mem_filter.1 hj).2
      · intro j₁ _ j₂ _ hne
        exact Disjoint.mono inter_subset_right inter_subset_right (hWdisj j₁ j₂ hne)
    have hsum_le : #B + m i₀ ≤ ∑ j : Fin r, m j := by
      rw [hB_card]
      have hnotmem : i₀ ∉ univ.filter (fun j : Fin r ↦ j.val < k) := by simp [i₀]
      rw [add_comm, ← sum_insert hnotmem]
      exact sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hcap_i₀ : #S * (Δ + 1) ^ 2 + (#B + m i₀) * (Δ + 1) ^ 3 ≤ #(W i₀) :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsum_le) _).trans (hcap i₀)
    obtain ⟨B', hBB', hdiffW, hdiffcard, hB'S, hB'B'⟩ :=
      exists_buffer_step hΔ (W i₀) S B (m i₀) hcap_i₀ hBS hBB
    have hB_disj_i₀ : Disjoint B (W i₀) := by
      rw [Finset.disjoint_left]
      intro b hb hbi₀
      rcases hBW b hb with ⟨j, hj, hbj⟩
      have hjne : j ≠ i₀ := fun heq ↦ by rw [heq] at hj; exact Nat.lt_irrefl k hj
      exact Finset.disjoint_left.1 (hWdisj j i₀ hjne) hbj hbi₀
    refine ⟨B', ?_, ?_, hB'S, hB'B'⟩
    · intro b hb
      by_cases hbB : b ∈ B
      · rcases hBW b hbB with ⟨j, hj, hbj⟩
        exact ⟨j, by omega, hbj⟩
      · exact ⟨i₀, by simp [i₀], hdiffW (mem_sdiff.2 ⟨hb, hbB⟩)⟩
    · intro i hi
      by_cases hik : i.val < k
      · have hine : i ≠ i₀ := fun heq ↦ by rw [heq] at hik; exact Nat.lt_irrefl k hik
        have heq : B' ∩ W i = B ∩ W i := by
          ext b
          simp only [mem_inter]
          refine ⟨fun ⟨hb', hbi⟩ ↦ ⟨?_, hbi⟩, fun ⟨hb, hbi⟩ ↦ ⟨hBB' hb, hbi⟩⟩
          by_contra hbB
          have hbi₀ : b ∈ W i₀ := hdiffW (mem_sdiff.2 ⟨hb', hbB⟩)
          exact Finset.disjoint_left.1 (hWdisj i i₀ hine) hbi hbi₀
        rw [heq, hBm i hik]
      · have hi_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
        subst hi_eq
        have heq : B' ∩ W i₀ = B' \ B := by
          ext b
          simp only [mem_inter, mem_sdiff]
          refine ⟨fun ⟨hb', hbi₀⟩ ↦ ⟨hb', fun hbB ↦ Finset.disjoint_left.1 hB_disj_i₀ hbB hbi₀⟩,
            fun h ↦ ⟨h.1, hdiffW (mem_sdiff.2 h)⟩⟩
        rw [heq, hdiffcard]

end DistanceBalls

/-! ### Section 3: Elementary Numerical and Sequential-Shrinking Lemmas -/

section NumericalHelpers

/-- Bernoulli-type exponential decay without transcendentals: if `0 < x ≤ 1 / 2` and `2 ≤ K * x`,
then `2 * (1 - x) ^ K ≤ 2 / 3`. -/
theorem bernoulli_decay_two_thirds {x : ℝ} {K : ℕ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2)
    (hKx : 2 ≤ (K : ℝ) * x) : 2 * (1 - x) ^ K ≤ 2 / 3 := by
  have h1x : 0 ≤ 1 - x := by linarith
  have hprod : (1 - x) * (1 + x) ≤ 1 := by nlinarith
  have hpow_prod : (1 - x) ^ K * (1 + x) ^ K ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hprod
  have hbern : 1 + (K : ℝ) * x ≤ (1 + x) ^ K := one_add_mul_le_pow (by linarith) K
  have h3le : (3 : ℝ) ≤ (1 + x) ^ K := by linarith
  have h3mul : 3 * (1 - x) ^ K ≤ (1 - x) ^ K * (1 + x) ^ K := by
    nlinarith [pow_nonneg h1x K]
  linarith

/-- Elementary quadratic-vs-exponential bound: `k ^ 2 / 32 ≤ (3 / 2) ^ k` for all `k : ℕ`. -/
theorem sq_div_le_three_halves_pow (k : ℕ) : (k : ℝ) ^ 2 / 32 ≤ (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> norm_num
    · push Not at hn
      have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hstep : ((n + 1 : ℕ) : ℝ) ^ 2 / 32 ≤ (3 / 2 : ℝ) * ((n : ℝ) ^ 2 / 32) := by
        push_cast; nlinarith
      calc
        ((n + 1 : ℕ) : ℝ) ^ 2 / 32 ≤ (3 / 2 : ℝ) * ((n : ℝ) ^ 2 / 32) := hstep
        _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ n := by nlinarith
        _ = (3 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ']

/-- Sequential shrinking extraction: if filtering `F` by a finite set `Z` of predicates (totally
ordered by an injective timestamp `stepNum`) reduces `#F` below `c ^ #Z * #F`, then there is a
first element `w ∈ Z` where the slice before `w` still has size at least `c ^ #P * #F` while
intersecting with `adj w` drops it strictly below `c` times that slice. -/
theorem exists_first_bad_step_finset {α β : Type*}
    (F : Finset α) (Z : Finset β) (stepNum : β → ℕ)
    (hinj : Set.InjOn stepNum (Z : Set β))
    (adj : β → α → Prop) [∀ z, DecidablePred (adj z)]
    {c : ℝ} (hc : 0 < c)
    (hlt : (#(F.filter fun a ↦ ∀ z ∈ Z, adj z a) : ℝ) < c ^ (#Z) * (#F : ℝ)) :
    ∃ w ∈ Z,
      let P := Z.filter fun z ↦ stepNum z < stepNum w
      let Fprev := F.filter fun a ↦ ∀ z ∈ P, adj z a
      c ^ (#P) * (#F : ℝ) ≤ (#Fprev : ℝ) ∧
        (#(Fprev.filter (adj w)) : ℝ) < c * (#Fprev : ℝ) := by
  classical
  let slice : Finset β → Finset α := fun A ↦ F.filter fun a ↦ ∀ z ∈ A, adj z a
  let badZ := Z.filter fun w ↦
    (#(slice (Z.filter fun z ↦ stepNum z ≤ stepNum w)) : ℝ) <
      c ^ (#(Z.filter fun z ↦ stepNum z ≤ stepNum w)) * (#F : ℝ)
  have hZne : Z.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hlt
  obtain ⟨w_max, hw_maxZ, hw_max_ge⟩ := Z.exists_max_image stepNum hZne
  have hbadZ_ne : badZ.Nonempty := by
    refine ⟨w_max, mem_filter.2 ⟨hw_maxZ, ?_⟩⟩
    have heq : Z.filter (fun z ↦ stepNum z ≤ stepNum w_max) = Z :=
      filter_true_of_mem fun z hz ↦ hw_max_ge z hz
    rw [heq]
    exact hlt
  obtain ⟨w, hwbad, hwmin⟩ := badZ.exists_min_image stepNum hbadZ_ne
  rcases mem_filter.1 hwbad with ⟨hwZ, hwlt⟩
  let P := Z.filter fun z ↦ stepNum z < stepNum w
  let Ple := Z.filter fun z ↦ stepNum z ≤ stepNum w
  have hPle_eq : Ple = insert w P := by
    ext z
    simp only [Ple, P, mem_filter, mem_insert]
    constructor
    · rintro ⟨hzZ, hle⟩
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · exact Or.inr ⟨hzZ, hlt'⟩
      · exact Or.inl (hinj hzZ hwZ heq')
    · rintro (rfl | ⟨hzZ, hlt'⟩)
      · exact ⟨hwZ, le_rfl⟩
      · exact ⟨hzZ, le_of_lt hlt'⟩
  have hwNotP : w ∉ P := by simp [P]
  have hPle_card : #Ple = #P + 1 := by rw [hPle_eq, card_insert_of_notMem hwNotP]
  have hslice_eq : slice Ple = (slice P).filter (adj w) := by
    ext a
    simp only [slice, hPle_eq, mem_filter, mem_insert, forall_eq_or_imp]
    tauto
  have hP_ge : c ^ (#P) * (#F : ℝ) ≤ (#(slice P) : ℝ) := by
    rcases P.eq_empty_or_nonempty with hPemp | hPne
    · have hsliceF : slice P = F := by simp [slice, hPemp]
      rw [hsliceF, hPemp, card_empty, pow_zero, one_mul]
    · obtain ⟨w', hw'P, hw'max⟩ := P.exists_max_image stepNum hPne
      rcases mem_filter.1 hw'P with ⟨hw'Z, hw'lt⟩
      have hPeq : P = Z.filter fun z ↦ stepNum z ≤ stepNum w' := by
        ext z
        simp only [P, mem_filter]
        refine ⟨fun ⟨hzZ, hlt'⟩ ↦ ⟨hzZ, hw'max z (mem_filter.2 ⟨hzZ, hlt'⟩)⟩,
          fun ⟨hzZ, hle'⟩ ↦ ⟨hzZ, lt_of_le_of_lt hle' hw'lt⟩⟩
      have hw'notbad : w' ∉ badZ := fun hmem ↦ by
        have := hwmin w' hmem
        omega
      rw [mem_filter] at hw'notbad
      push Not at hw'notbad
      rw [hPeq]
      exact hw'notbad hw'Z
  refine ⟨w, hwZ, hP_ge, ?_⟩
  rw [← hslice_eq]
  have hmul : c ^ (#Ple) * (#F : ℝ) ≤ c * (#(slice P) : ℝ) := by
    rw [hPle_card, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hP_ge hc.le
  exact hwlt.trans_le hmul

end NumericalHelpers

/-! ### Section 4: Complete-Between Hall Embedding and Exact-Fiber Padding -/

section BaseAndPadding

/-- Complete-partite restricted embedding via Hall's Marriage Theorem: if every edge of `R` is
complete between pairwise-disjoint clusters `V i`, every fiber fits in `V i`, and every
restricted vertex `u ∈ S` has target `T u ⊆ V (c u)` of size at least `#{w ∈ S | c w = c u}`,
then `H` admits a restricted copy in `G`. -/
theorem exists_copy_restricted_of_complete_hall {α β : Type*}
    [Fintype β] {r : ℕ} (R : SimpleGraph (Fin r)) (G : SimpleGraph α) (H : SimpleGraph β)
    (V : Fin r → Finset α) (c : H →g R) (S : Finset β) (T : β → Finset α)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j))
    (hcard : ∀ i : Fin r, #{u : β | c u = i} ≤ #(V i))
    (hcomp : ∀ i j : Fin r, R.Adj i j → ∀ a ∈ V i, ∀ b ∈ V j, G.Adj a b)
    (hT : ∀ u ∈ S, T u ⊆ V (c u) ∧ #{w ∈ S | c w = c u} ≤ #(T u)) :
    ∃ φ : H.Copy G, (∀ u : β, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u := by
  classical
  have hpart : ∀ i : Fin r, ∃ f : {u : β // c u = i} ↪ V i,
      ∀ u : {u : β // c u = i}, u.val ∈ S → (f u).val ∈ T u.val := by
    intro i
    let Si := S.filter fun u ↦ c u = i
    have hHall : ∀ X : Finset {u : β // u ∈ Si},
        #X ≤ #(X.biUnion fun u ↦ T u.val) := by
      intro X
      rcases X.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
      · simp
      · have hu₀S : u₀.val ∈ S := (mem_filter.1 u₀.property).1
        have hcu₀ : c u₀.val = i := (mem_filter.1 u₀.property).2
        have hXle : #X ≤ #Si := by
          have : #X ≤ Fintype.card {u : β // u ∈ Si} := card_le_univ X
          simpa using this
        have hSile : #Si ≤ #(T u₀.val) := by
          simpa [Si, hcu₀] using (hT u₀.val hu₀S).2
        exact (hXle.trans hSile).trans
          (card_le_card (subset_biUnion_of_mem (fun u : {u : β // u ∈ Si} ↦ T u.val) hu₀))
    obtain ⟨g, hginj, hgT⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun u : {u : β // u ∈ Si} ↦ T u.val)).1 hHall
    let Wi := univ.filter fun u : β ↦ c u = i
    let img := univ.image g
    have himgV : img ⊆ V i := by
      intro a ha
      rcases mem_image.1 ha with ⟨u, _, rfl⟩
      have huS : u.val ∈ S := (mem_filter.1 u.property).1
      have hcu : c u.val = i := (mem_filter.1 u.property).2
      exact hcu ▸ (hT u.val huS).1 (hgT u)
    have hSiWi : Si ⊆ Wi := fun u hu ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩
    have hrem : #(Wi \ Si) ≤ #(V i \ img) := by
      rw [card_sdiff_of_subset hSiWi, card_sdiff_of_subset himgV,
        card_image_of_injective _ hginj, card_univ, Fintype.card_coe]
      have hWi : #Wi ≤ #(V i) := hcard i
      omega
    let e : ↥(Wi \ Si) ↪ ↥(V i \ img) := Classical.choice <|
      Function.Embedding.nonempty_of_card_le
        (by rw [Fintype.card_coe, Fintype.card_coe]; exact hrem)
    let fFun : {u : β // c u = i} → V i := fun u ↦
      if hu : u.val ∈ Si then
        ⟨g ⟨u.val, hu⟩, himgV (mem_image_of_mem g (mem_univ _))⟩
      else
        let y := e ⟨u.val, mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, u.property⟩, hu⟩⟩
        ⟨y.val, (mem_sdiff.1 y.property).1⟩
    have hf_inj : Function.Injective fFun := by
      intro u v huv
      apply Subtype.ext
      have hval := congrArg Subtype.val huv
      by_cases hu : u.val ∈ Si <;> by_cases hv : v.val ∈ Si
      · simp only [fFun, hu, hv, ↓reduceDIte] at hval
        exact congrArg (Subtype.val : {x : β // x ∈ Si} → β) (hginj hval)
      · simp only [fFun, hu, hv, ↓reduceDIte] at hval
        exact absurd (hval ▸ mem_image_of_mem g (mem_univ (⟨u.val, hu⟩ : {x : β // x ∈ Si})))
          (mem_sdiff.1 (e _).property).2
      · simp only [fFun, hu, hv, ↓reduceDIte] at hval
        exact absurd (hval.symm ▸ mem_image_of_mem g (mem_univ (⟨v.val, hv⟩ : {x : β // x ∈ Si})))
          (mem_sdiff.1 (e _).property).2
      · simp only [fFun, hu, hv, ↓reduceDIte] at hval
        exact congrArg (Subtype.val : ↥(Wi \ Si) → β) (e.injective (Subtype.ext hval))
    refine ⟨⟨fFun, hf_inj⟩, fun u huS ↦ ?_⟩
    have huSi : u.val ∈ Si := mem_filter.2 ⟨huS, u.property⟩
    simpa [fFun, huSi] using hgT ⟨u.val, huSi⟩
  choose f hfT using hpart
  let φFun : β → α := fun u ↦ (f (c u) ⟨u, rfl⟩).val
  have hφV : ∀ u : β, φFun u ∈ V (c u) := fun u ↦ (f (c u) ⟨u, rfl⟩).property
  have hφ_inj : Function.Injective φFun := by
    intro u v huv
    have hc : c u = c v := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj (c u) (c v) hne) (hφV u) (huv ▸ hφV v)
    generalize hi : c u = i
    have hj : c v = i := hc.symm.trans hi
    have hsub : (⟨u, hi⟩ : {w : β // c w = i}) = ⟨v, hj⟩ := by
      apply (f i).injective
      apply Subtype.ext
      have h1 : φFun u = (f i ⟨u, hi⟩).val := by cases hi; rfl
      have h2 : φFun v = (f i ⟨v, hj⟩).val := by cases hj; rfl
      rw [← h1, ← h2, huv]
    exact congrArg Subtype.val hsub
  refine ⟨⟨⟨φFun, fun {u v} huv ↦ hcomp (c u) (c v) (c.map_rel huv)
    (φFun u) (hφV u) (φFun v) (hφV v)⟩, hφ_inj⟩, hφV, fun u huS ↦ hfT (c u) ⟨u, rfl⟩ huS⟩

/-- Exact-fiber padding: adding isolated vertices inside each color class turns any
`#{u | c u = i} ≤ #(V i)` instance into an exact-fiber instance `#{u | c' u = i} = #(V i)` while
preserving maximum degree, restricted counts, and target densities, and any restricted copy of the
padded graph restricts back to a restricted copy of `H`. -/
theorem reduce_to_exact_fibers.{u, v} {α : Type u} {β : Type v} [Fintype β] {r Δ : ℕ}
    (R : SimpleGraph (Fin r)) (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel H.Adj]
    (V : Fin r → Finset α) (c : H →g R) (S : Finset β) (T : β → Finset α)
    (hΔ : ∀ u : β, H.degree u ≤ Δ)
    (hcard : ∀ i : Fin r, #{u : β | c u = i} ≤ #(V i))
    (hexact : ∀ {β' : Type v} [Fintype β'] (H' : SimpleGraph β') [DecidableRel H'.Adj]
      (c' : H' →g R) (S' : Finset β') (T' : β' → Finset α),
      (∀ u : β', H'.degree u ≤ Δ) →
      (∀ i : Fin r, #{u : β' | c' u = i} = #(V i)) →
      (∀ i : Fin r, #{u ∈ S' | c' u = i} = #{u ∈ S | c u = i}) →
      (∀ u ∈ S', ∃ u₀ ∈ S, c' u = c u₀ ∧ T' u = T u₀) →
      ∃ φ' : H'.Copy G, (∀ u : β', φ' u ∈ V (c' u)) ∧ ∀ u ∈ S', φ' u ∈ T' u) :
    ∃ φ : H.Copy G, (∀ u : β, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u := by
  classical
  let Pad := Σ i : Fin r, Fin (#(V i) - #{u : β | c u = i})
  let β' := β ⊕ Pad
  let H' : SimpleGraph β' :=
    { Adj := fun x y ↦ match x, y with
        | Sum.inl u, Sum.inl v => H.Adj u v
        | _, _ => False
      symm := ⟨fun x y h ↦ by
        cases x <;> cases y <;> first | exact False.elim h | exact h.symm⟩
      loopless := ⟨fun x h ↦ by
        cases x <;> first | exact False.elim h | exact H.loopless.irrefl _ h⟩ }
  let c' : H' →g R :=
    { toFun := Sum.elim c Sigma.fst
      map_rel' := fun {x y} h ↦ by
        cases x <;> cases y <;> first | exact False.elim h | exact c.map_rel h }
  let S' : Finset β' := S.map ⟨Sum.inl, Sum.inl_injective⟩
  let T' : β' → Finset α := Sum.elim T (fun _ ↦ ∅)
  have hΔ' : ∀ u : β', H'.degree u ≤ Δ := by
    rintro (u | p)
    · have hnb : H'.neighborFinset (Sum.inl u) =
          (H.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x
        cases x <;> simp [H', mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, hnb, card_map, card_neighborFinset_eq_degree]
      exact hΔ u
    · have hnb : H'.neighborFinset (Sum.inr p) = ∅ := by
        ext x; cases x <;> simp [H', mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, hnb, card_empty]
      exact Nat.zero_le _
  have hcard' : ∀ i : Fin r, #{u : β' | c' u = i} = #(V i) := by
    intro i
    let A : Finset β' := (univ.filter fun u : β ↦ c u = i).map ⟨Sum.inl, Sum.inl_injective⟩
    let B : Finset β' :=
      (univ : Finset (Fin (#(V i) - #{u : β | c u = i}))).map
        ⟨fun k ↦ Sum.inr ⟨i, k⟩, fun _ _ h ↦ by cases h; rfl⟩
    have heq : (univ.filter fun u : β' ↦ c' u = i) = A ∪ B := by
      ext x
      cases x with
      | inl u => simp [A, B, c']
      | inr p =>
        rcases p with ⟨j, k⟩
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_map,
          Function.Embedding.coeFn_mk, A, B, c']
        constructor
        · rintro rfl; exact Or.inr ⟨k, rfl⟩
        · rintro (⟨_, _, h⟩ | ⟨_, h⟩)
          · cases h
          · cases h; rfl
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases mem_map.1 hxA with ⟨_, _, rfl⟩
      rcases mem_map.1 hxB with ⟨_, _, h⟩
      cases h
    rw [heq, card_union_of_disjoint hdisjAB, card_map, card_map, card_univ, Fintype.card_fin]
    exact Nat.add_sub_of_le (hcard i)
  have hS' : ∀ i : Fin r, #{u ∈ S' | c' u = i} = #{u ∈ S | c u = i} := by
    intro i
    have heq : S'.filter (fun u ↦ c' u = i) =
        (S.filter fun u ↦ c u = i).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x
      cases x <;> simp [S', c']
    rw [heq, card_map]
  have hT' : ∀ u ∈ S', ∃ u₀ ∈ S, c' u = c u₀ ∧ T' u = T u₀ := by
    intro u hu
    rcases mem_map.1 hu with ⟨u₀, hu₀, rfl⟩
    exact ⟨u₀, hu₀, rfl, rfl⟩
  obtain ⟨φ', hφ'V, hφ'T⟩ := hexact H' c' S' T' hΔ' hcard' hS' hT'
  refine ⟨⟨⟨fun u ↦ φ' (Sum.inl u), fun {u v} huv ↦ φ'.toHom.map_rel huv⟩,
    fun u v h ↦ Sum.inl_injective (φ'.injective h)⟩,
    fun u ↦ hφ'V (Sum.inl u), fun u hu ↦ hφ'T (Sum.inl u) (mem_map_of_mem _ hu)⟩

end BaseAndPadding

end SimpleGraph
