/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.OddEndSegments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The setting for a 2-breaker

This file fixes a 2-breaker made of a staircase with banister `a₀-R₀-b₀` and an anticonnected set
`Q`, with `Q` maximal for the staircase. It records the basic facts of this setting. It also shows
that the first vertex `s` and the last vertex `t` of the banister that are complete to `Q` are
distinct, and that the segments `a₀-⋯-s` and `t-⋯-b₀` are odd.

## Main definitions

* `TwoBreakerSetup`: the 2-breaker with `Q` maximal

## Main results

* `exists_twoBreakerSetup`: the setting exists
* `exists_first_last_complete_of_twoBreakerSetup`: the odd end segments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The setting for a 2-breaker: the hypotheses of the 2-breaker theorem, a 2-breaker made of a
staircase with banister `a₀-R₀-b₀` and an anticonnected set `Q`, and the choice that `Q` is maximal
for this staircase. -/
structure TwoBreakerSetup (G : SimpleGraph V) (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V)
    (Q : Set V) : Prop where
  /-- The graph is Berge. -/
  isBerge : IsBerge G
  /-- The graph has no appearance of `K₄`. -/
  not_appears_K4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4))
  /-- The graph has no even prism. -/
  not_exists_isEvenPrism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃
  /-- The graph has no 1-breaker. -/
  not_exists_isOneBreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q'
  /-- The staircase and `Q` form a 2-breaker. -/
  isTwoBreaker : IsTwoBreaker G A C B a₀ R₀ b₀ Q
  /-- For this staircase, no larger set than `Q` forms a 2-breaker. -/
  maximal : ∀ Q' : Set V, Q ⊆ Q' → IsTwoBreaker G A C B a₀ R₀ b₀ Q' → Q' = Q

namespace TwoBreakerSetup

variable {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} {Q : Set V}

/-- The staircase is strongly maximal. -/
theorem staircase_stronglyMaximal (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    StronglyMaximalStaircase G A C B a₀ R₀ b₀ := h.isTwoBreaker.stronglyMaximal

/-- The staircase is maximal. -/
theorem staircase_maximal (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    MaximalStaircase G A C B a₀ R₀ b₀ := h.isTwoBreaker.stronglyMaximal.1

/-- The data form a staircase. -/
theorem staircase (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    IsStaircase G A C B a₀ R₀ b₀ := h.isTwoBreaker.stronglyMaximal.1.1

/-- The strip is step-connected. -/
theorem strip_stepConnected (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : StepConnected G A C B :=
  h.staircase.stepConnected

private theorem banister (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    IsBanister G A C B a₀ R₀ b₀ :=
  h.staircase.isBanister

/-- The banister is a path from `a₀` to `b₀`. -/
theorem isPathFrom_banister (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    IsPathFrom G R₀ a₀ b₀ :=
  h.banister.isPathFrom

/-- The banister is an induced path. -/
theorem isPathList_banister (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : IsPathList G R₀ :=
  h.banister.isPathFrom.1

/-- The vertex `a₀` is a left star. -/
theorem isLeftStar_a₀ (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : IsLeftStar G A C B a₀ :=
  h.banister.isLeftStar

/-- The vertex `b₀` is a right star. -/
theorem isRightStar_b₀ (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : IsRightStar G A C B b₀ :=
  h.banister.isRightStar

/-- The interior of the banister has no neighbour in the strip. -/
theorem interior_anticomplete_strip (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    G.IsAntiCompleteBetween {u : V | u ∈ interior R₀} (A ∪ B ∪ C) :=
  h.banister.interior_anticomplete

/-- No vertex of the banister lies in the strip. -/
theorem banister_not_mem_strip (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∀ v ∈ R₀, v ∉ A ∪ B ∪ C :=
  h.banister.notMem

private theorem lenR₀ (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : 3 ≤ pathLength R₀ :=
  h.staircase.three_le_length

/-- The set `Q` is anticonnected. -/
theorem anticonnectedSet_Q (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : AnticonnectedSet G Q :=
  h.isTwoBreaker.q_spec.2

/-- No vertex of `Q` lies in the staircase. -/
theorem Q_not_mem_staircase (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∀ q ∈ Q, q ∉ staircaseVertices A C B R₀ := h.isTwoBreaker.q_spec.1

/-- Some vertex of `A` is complete to `Q`. -/
theorem exists_vertexComplete_mem_A (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∃ a ∈ A, VertexComplete G a Q := h.isTwoBreaker.exists_complete.1

/-- Some vertex of `B` is complete to `Q`. -/
theorem exists_vertexComplete_mem_B (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∃ b ∈ B, VertexComplete G b Q := h.isTwoBreaker.exists_complete.2

/-- The vertex `a₀` is not complete to `Q`. -/
theorem not_vertexComplete_a₀ (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : ¬ VertexComplete G a₀ Q :=
  h.isTwoBreaker.not_complete.1

/-- The vertex `b₀` is not complete to `Q`. -/
theorem not_vertexComplete_b₀ (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : ¬ VertexComplete G b₀ Q :=
  h.isTwoBreaker.not_complete.2

private theorem existsR₀Complete (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∃ r : V, r ∈ R₀ ∧ VertexComplete G r Q := h.isTwoBreaker.exists_banister_complete

/-! ### Elementary bookkeeping about `R₀` -/

/-- The banister has at least one vertex. -/
theorem length_pos (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : 0 < R₀.length :=
  path_length_pos h.isPathList_banister

/-- The banister has at least four vertices. -/
theorem four_le_length (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : 4 ≤ R₀.length := by
  have := h.lenR₀
  have := pathLength.eq_1 R₀
  have := h.length_pos
  omega

/-- The first vertex of the banister is `a₀`. -/
theorem getElem_zero (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    R₀[0]'h.length_pos = a₀ :=
  getElem_zero_of_head? h.isPathFrom_banister.2.1 h.length_pos

/-- The last vertex of the banister is `b₀`. -/
theorem getElem_last (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    R₀[R₀.length - 1]'(by have := h.length_pos; omega) = b₀ :=
  getElem_last_of_getLast? h.isPathFrom_banister.2.2 h.length_pos

/-- No vertex of the banister lies in `Q`, because `Q` is outside the staircase. -/
theorem not_mem_Q_of_mem_banister (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) : ∀ w ∈ R₀, w
    ∉ Q := by
  intro w hw hwQ
  exact h.Q_not_mem_staircase w hwQ (Or.inl hw)

/-- No vertex of the strip lies in `Q`, because `Q` is outside the staircase. -/
theorem not_mem_Q_of_mem_strip (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∀ w ∈ A ∪ B ∪ C, w ∉ Q := by
  intro w hw hwQ
  exact h.Q_not_mem_staircase w hwQ (Or.inr hw)

/-- No vertex of the strip lies on the banister. -/
theorem not_mem_banister_of_mem_strip (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∀ w ∈ A ∪ B ∪ C, w ∉ R₀ :=
  fun w hw hwR => h.banister_not_mem_strip w hwR hw

/-- The banister has odd length. -/
theorem odd_banister (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    Odd (pathLength R₀) :=
  (odd_rungs_and_odd_banister G h.isBerge h.not_exists_isEvenPrism A C B h.strip_stepConnected
    a₀ b₀ R₀ h.banister).2

/-- The only neighbour of a vertex of `A` on the banister is `a₀`. -/
theorem adj_mem_A_iff (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {a : V} (ha : a ∈ A)
    (k : ℕ) (hk : k < R₀.length) :
    G.Adj a (R₀[k]'hk) ↔ k = 0 := by
  have hlen := h.four_le_length
  constructor
  · intro hadj
    by_contra hk0
    rcases Nat.lt_or_ge k (R₀.length - 1) with hklt | hkge
    · exact h.interior_anticomplete_strip (getElem_mem_interior h.isPathList_banister hk (by omega)
        (by omega))
        (Or.inl (Or.inl ha)) hadj.symm
    · have hkeq : k = R₀.length - 1 := by omega
      subst hkeq
      rw [h.getElem_last] at hadj
      exact h.isRightStar_b₀.anticomplete a (Or.inl ha) hadj.symm
  · rintro rfl
    have := h.isLeftStar_a₀.complete a ha
    rw [h.getElem_zero]
    exact this.symm

/-- The only neighbour of a vertex of `B` on the banister is `b₀`. -/
theorem adj_mem_B_iff (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {b : V} (hb : b ∈ B)
    (k : ℕ) (hk : k < R₀.length) :
    G.Adj b (R₀[k]'hk) ↔ k = R₀.length - 1 := by
  have hlen := h.four_le_length
  constructor
  · intro hadj
    by_contra hk0
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [h.getElem_zero] at hadj
      exact h.isLeftStar_a₀.anticomplete b (Or.inl hb) hadj.symm
    · exact h.interior_anticomplete_strip (getElem_mem_interior h.isPathList_banister hk hkpos (by
        omega))
        (Or.inl (Or.inr hb)) hadj.symm
  · rintro rfl
    have := h.isRightStar_b₀.complete b hb
    rw [h.getElem_last]
    exact this.symm

end TwoBreakerSetup

/-! ### The left–right exchange

The setting is symmetric under exchanging `A` with `B`, `a₀` with `b₀` and reversing `R₀`. The
staircase notions are already known to be symmetric; here the 2-breaker and the setting follow. -/

private theorem staircaseVertices_swap (A C B : Set V) (R₀ : List V) :
    staircaseVertices B C A R₀.reverse = staircaseVertices A C B R₀ := by
  ext v
  simp only [staircaseVertices, Set.mem_union, Set.mem_ofPred_eq, List.mem_reverse]
  tauto

private theorem isTwoBreaker_swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V} (h : IsTwoBreaker G A C B a₀ R₀ b₀ Q) :
    IsTwoBreaker G B C A b₀ R₀.reverse a₀ Q := by
  obtain ⟨hsm, ⟨hout, hanti⟩, ⟨hA, hB⟩, ⟨ha₀, hb₀⟩, r, hrR, hrQ⟩ := h
  refine ⟨stronglyMaximalStaircase_swap.mp hsm,
    ⟨?_, hanti⟩, ⟨hB, hA⟩, ⟨hb₀, ha₀⟩, r, by rwa [List.mem_reverse], hrQ⟩
  intro q hq
  rw [staircaseVertices_swap]
  exact hout q hq

/-- Exchanging the two ends of the strip and reversing the banister keeps the setting. -/
theorem TwoBreakerSetup.swap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    {Q : Set V} (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    TwoBreakerSetup G B C A b₀ R₀.reverse a₀ Q := by
  refine ⟨h.isBerge, h.not_appears_K4, h.not_exists_isEvenPrism, h.not_exists_isOneBreaker,
    isTwoBreaker_swap h.isTwoBreaker, ?_⟩
  intro Q' hsub hQ'
  refine h.maximal Q' hsub ?_
  have := isTwoBreaker_swap hQ'
  rwa [List.reverse_reverse] at this

/-! ### Choosing the 2-breaker with `Q` maximal -/

/-- If `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker, and `G` has a
2-breaker, then the setting exists, with `Q` maximal for its staircase. -/
theorem exists_twoBreakerSetup [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (h2breaker : ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
      IsTwoBreaker G A C B a₀ R₀ b₀ Q) :
    ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
      TwoBreakerSetup G A C B a₀ R₀ b₀ Q := by
  obtain ⟨A, C, B, a₀, R₀, b₀, Q₀, hQ₀⟩ := h2breaker
  set 𝒬 : Set (Set V) := {Q' : Set V | IsTwoBreaker G A C B a₀ R₀ b₀ Q'} with h𝒬
  obtain ⟨Q, hQmax⟩ := Set.Finite.exists_maximal (Set.toFinite 𝒬) ⟨Q₀, hQ₀⟩
  refine ⟨A, C, B, a₀, R₀, b₀, Q, hG, hK4, hprism, hbreaker, hQmax.1, ?_⟩
  intro Q' hsub hQ'
  exact Set.Subset.antisymm (hQmax.2 hQ' hsub) hsub

/-! ### The first and last complete vertices of the banister -/

/-- In the setting for a 2-breaker, let `s` be the first vertex of the banister complete to `Q` and
`t` the last one. Then `s` comes strictly before `t`, the segment from `a₀` to `s` has odd length,
and the segment from `t` to `b₀` has odd length. -/
theorem exists_first_last_complete_of_twoBreakerSetup [Finite V] {G : SimpleGraph V}
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) :
    ∃ (iS iT : ℕ) (hiS : iS < R₀.length) (hiT : iT < R₀.length),
      0 < iS ∧ iT < R₀.length - 1 ∧ iS < iT ∧
      VertexComplete G (R₀[iS]'hiS) Q ∧ VertexComplete G (R₀[iT]'hiT) Q ∧
      (∀ (k : ℕ) (hk : k < R₀.length), k < iS → ¬ VertexComplete G (R₀[k]'hk) Q) ∧
      (∀ (k : ℕ) (hk : k < R₀.length), iT < k → ¬ VertexComplete G (R₀[k]'hk) Q) ∧
      Odd iS ∧ Odd (R₀.length - 1 - iT) := by
  classical
  have hlen := h.four_le_length
  have hpos := h.length_pos
  obtain ⟨a, haA, haQ⟩ := h.exists_vertexComplete_mem_A
  obtain ⟨b, hbB, hbQ⟩ := h.exists_vertexComplete_mem_B
  have haR : a ∉ R₀ := h.not_mem_banister_of_mem_strip a (Or.inl (Or.inl haA))
  have hbR : b ∉ R₀ := h.not_mem_banister_of_mem_strip b (Or.inl (Or.inr hbB))
  -- the set of positions of `Q`-complete vertices of `R₀` is nonempty
  have hP : ∃ k : ℕ, ∃ hk : k < R₀.length, VertexComplete G (R₀[k]'hk) Q := by
    obtain ⟨r, hrR, hrQ⟩ := h.existsR₀Complete
    obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem hrR
    exact ⟨k, hk, by rw [hkr]; exact hrQ⟩
  set iS : ℕ := Nat.find hP with hiSdef
  obtain ⟨hiS, hiScomp⟩ := Nat.find_spec hP
  have hiSmin : ∀ (k : ℕ) (hk : k < R₀.length), k < iS →
      ¬ VertexComplete G (R₀[k]'hk) Q := by
    intro k hk hklt hcomp
    exact Nat.find_min hP hklt ⟨hk, hcomp⟩
  have hP' : ∃ k : ℕ, ∃ hk : k < R₀.length,
      VertexComplete G (R₀[R₀.length - 1 - k]'(by omega)) Q := by
    refine ⟨R₀.length - 1 - iS, by omega, ?_⟩
    have : R₀.length - 1 - (R₀.length - 1 - iS) = iS := by omega
    simpa [this] using hiScomp
  set jT : ℕ := Nat.find hP' with hjTdef
  obtain ⟨hjT, hjTcomp⟩ := Nat.find_spec hP'
  set iT : ℕ := R₀.length - 1 - jT with hiTdef
  have hiT : iT < R₀.length := by omega
  have hiTcomp : VertexComplete G (R₀[iT]'hiT) Q := hjTcomp
  have hiTmax : ∀ (k : ℕ) (hk : k < R₀.length), iT < k →
      ¬ VertexComplete G (R₀[k]'hk) Q := by
    intro k hk hklt hcomp
    refine Nat.find_min hP' (m := R₀.length - 1 - k) (by omega) ⟨by omega, ?_⟩
    have hkk : R₀.length - 1 - (R₀.length - 1 - k) = k := by omega
    simpa [hkk] using hcomp
  -- `a₀` and `b₀` are not `Q`-complete, so `0 < iS` and `iT < R₀.length - 1`
  have hget : ∀ (k l : ℕ) (hk : k < R₀.length) (hl : l < R₀.length),
      k = l → (R₀[k]'hk) = (R₀[l]'hl) := by
    rintro k l hk hl rfl; rfl
  have hiS0 : 0 < iS := by
    by_contra hcon
    refine h.not_vertexComplete_a₀ ?_
    rw [← h.getElem_zero, ← hget iS 0 hiS hpos (by omega)]
    exact hiScomp
  have hiTlast : iT < R₀.length - 1 := by
    by_contra hcon
    refine h.not_vertexComplete_b₀ ?_
    rw [← h.getElem_last, ← hget iT (R₀.length - 1) hiT (by omega) (by omega)]
    exact hiTcomp
  have hiSiT : iS ≤ iT := by
    by_contra hcon
    exact hiTmax iS hiS (by omega) hiScomp
  have hoddS : Odd iS :=
    odd_prefix_of_first_complete G h.isBerge Q h.anticonnectedSet_Q R₀ h.isPathList_banister iS hiS
        hiS0 hiScomp
      hiSmin h.not_mem_Q_of_mem_banister a haR haQ (fun k hk => h.adj_mem_A_iff haA k hk) b hbQ
      (fun k hk hklt => by
        rw [h.adj_mem_B_iff hbB k hk]; omega)
  have hoddT : Odd (R₀.length - 1 - iT) :=
    odd_suffix_of_last_complete G h.isBerge Q h.anticonnectedSet_Q R₀ h.isPathList_banister iT hiT
        hiTlast hiTcomp
      hiTmax h.not_mem_Q_of_mem_banister b hbR hbQ (fun k hk => h.adj_mem_B_iff hbB k hk) a haQ
      (fun k hk hklt => by
        rw [h.adj_mem_A_iff haA k hk]; omega)
  have hiSneiT : iS ≠ iT := by
    intro hEq
    have hodd := h.odd_banister
    rw [pathLength.eq_1] at hodd
    obtain ⟨m, hm⟩ := hoddS
    obtain ⟨n, hn⟩ := hoddT
    rw [← hEq] at hn
    obtain ⟨p, hp⟩ := hodd
    omega
  exact ⟨iS, iT, hiS, hiT, hiS0, hiTlast, lt_of_le_of_ne hiSiT hiSneiT, hiScomp, hiTcomp,
    hiSmin, hiTmax, hoddS, hoddT⟩

end PaperLib.PerfectGraph
