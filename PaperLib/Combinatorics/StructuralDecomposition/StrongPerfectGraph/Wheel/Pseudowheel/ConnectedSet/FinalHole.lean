/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.MinimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.HoleCompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.HoleThroughSet
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The final hole

Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to `pₙ`.
Let `F` be a smallest connected set off `X ∪ Y` and `P`, with no `Y`-complete vertex, that has no
covering subpath. With no attachment before a complete vertex, a hole through `p₁`, part of `P` and
a path through `F` has an odd number of at least three `Y`-complete edges. This contradicts the
parity of complete edges.

## Main results

* `false_of_minimal_bad_set`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Greatest index below `n` satisfying `Q`. -/
private theorem exists_greatest {Q : ℕ → Prop} : ∀ n : ℕ, (∃ k, k < n ∧ Q k) →
    ∃ k, k < n ∧ Q k ∧ ∀ m, m < n → Q m → m ≤ k := by
  classical
  intro n
  induction n with
  | zero => rintro ⟨k, hk, -⟩; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro hex
    by_cases hQ : Q n
    · exact ⟨n, by omega, hQ, fun m hm _ => by omega⟩
    · have hex' : ∃ k, k < n ∧ Q k := by
        obtain ⟨k, hk, hQk⟩ := hex
        refine ⟨k, ?_, hQk⟩
        rcases (by omega : k < n ∨ k = n) with h | h
        · exact h
        · exact absurd (h ▸ hQk) hQ
      obtain ⟨k, hk, hQk, hmax⟩ := ih hex'
      refine ⟨k, by omega, hQk, ?_⟩
      intro m hm hQm
      rcases (by omega : m < n ∨ m = n) with h | h
      · exact hmax m h hQm
      · exact absurd (h ▸ hQm) hQ

/-- Equal indices yield equal elements of a list. -/
private theorem getElem_congr_idx' (l : List V) {a b : ℕ} (h : a = b) (ha : a < l.length)
    (hb : b < l.length) : (l[a]'ha) = (l[b]'hb) := by
  subst h; rfl

/-- Every contiguous slice of `p` is an infix of `p`. -/
private theorem slice_infix (p : List V) (i m : ℕ) : (p.drop i).take m <:+: p := by
  refine ⟨p.take i, (p.drop i).drop m, ?_⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- When `F` has no covering subpath and no attachment strictly between `0` and `b` (the last
`Y`-complete index), `p₁` is an attachment of `F` and there is a least attachment at or after `b`.
-/
private theorem exists_first_and_least_after_complete {G : SimpleGraph V} {X Y F : Set V}
    {P : List V} {p₁ pₙ : V} {b : ℕ} (hP : IsPathList G P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hFuncov : ¬ HasCoveringSubpath G X Y P p₁ pₙ F)
    (hbn2 : b < P.length - 1)
    (hbmax : ∀ m (hm : m < P.length), VertexComplete G (P[m]'hm) Y → m ≤ b)
    (hnoatt_lt : ∀ (k : ℕ) (hk : k < P.length), 0 < k → k < b →
      (P[k]'hk) ∉ attachments G F {w : V | w ∈ P}) :
    p₁ ∈ attachments G F {w : V | w ∈ P} ∧
      ∃ (c : ℕ) (hc : c < P.length), b ≤ c ∧ (P[c]'hc) ∈ attachments G F {w : V | w ∈ P} ∧
        ∀ (k : ℕ) (hk : k < P.length), b ≤ k → k < c →
          (P[k]'hk) ∉ attachments G F {w : V | w ∈ P} := by
  classical
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hp₁att : p₁ ∈ attachments G F {w : V | w ∈ P} := by
    by_contra hcon
    refine hFuncov ⟨(P.drop b).take (P.length - 1 - b + 1),
      isPathList_slice hP hbn2 hnlt, slice_infix P _ _, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨hwP, hwf⟩ := hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (show w ∈ P from hwP)
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact absurd (by rw [← hp0]; exact ⟨hwP, hwf⟩) hcon
      · rcases Nat.lt_or_ge k b with hlt | hge
        · exact absurd ⟨hwP, hwf⟩ (hnoatt_lt k hk hkpos hlt)
        · exact (mem_slice_iff P (le_of_lt hbn2) hnlt).mpr ⟨k, hk, hge, by omega, rfl⟩
    · intro w hw hwY
      obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_interior_slice_iff hP hbn2 hnlt).mp hw
      exact absurd (hbmax k hk hwY) (by omega)
    · intro _
      exact Or.inr ((mem_slice_iff P (le_of_lt hbn2) hnlt).mpr
        ⟨P.length - 1, hnlt, by omega, le_rfl, hpn⟩)
  have hexc : ∃ t : ℕ, ∃ h : b + t < P.length,
      (P[b + t]'h) ∈ attachments G F {w : V | w ∈ P} := by
    by_contra hcon
    push Not at hcon
    refine hFuncov ⟨[p₁], isPathList_singleton G p₁, ?_, ?_, ?_, ?_⟩
    · obtain ⟨s, t, hst⟩ := List.append_of_mem (mem_of_head?_eq_some hhead)
      exact ⟨s, t, by rw [hst]; simp⟩
    · intro w hw
      obtain ⟨hwP, hwf⟩ := hw
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (show w ∈ P from hwP)
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hp0]; simp
      · rcases Nat.lt_or_ge k b with hlt | hge
        · exact absurd ⟨hwP, hwf⟩ (hnoatt_lt k hk hkpos hlt)
        · exfalso
          have hcon' := hcon (k - b) (by omega)
          rw [getElem_congr_idx' P (by omega : b + (k - b) = k) (by omega) hk] at hcon'
          exact hcon' ⟨hwP, hwf⟩
    · intro w hw; simp [interior] at hw
    · intro _; exact Or.inl (by ext w; simp)
  obtain ⟨hclen, hcatt⟩ := Nat.find_spec hexc
  refine ⟨hp₁att, b + Nat.find hexc, hclen, by omega, hcatt, ?_⟩
  intro k hk h1 h2 hmem
  refine Nat.find_min hexc (m := k - b) (by omega) ⟨by omega, ?_⟩
  rw [getElem_congr_idx' P (by omega : b + (k - b) = k) (by omega) hk]
  exact hmem

/-- The `Y`-complete edges of the constructed hole match those of `P`. -/
private theorem yEdges_hole_eq_yEdges_path {G : SimpleGraph V} {Y F : Set V}
    {P Qp : List V} {b c : ℕ} (hbc : b ≤ c)
    (hbmax : ∀ m (hm : m < P.length), VertexComplete G (P[m]'hm) Y → m ≤ b)
    (hQint : ∀ w ∈ interior Qp, w ∈ F) (hFY : ∀ f ∈ F, ¬ VertexComplete G f Y) :
    yEdges G Y (P.take (c + 1) ++ (interior Qp).reverse) = yEdges G Y P := by
  have hto : ∀ w ∈ P.take (c + 1) ++ (interior Qp).reverse, VertexComplete G w Y → w ∈ P := by
    intro w hw hwY
    rcases List.mem_append.mp hw with h | h
    · exact List.mem_of_mem_take h
    · exact absurd hwY (hFY _ (hQint _ (List.mem_reverse.mp h)))
  have hfrom : ∀ w ∈ P, VertexComplete G w Y →
      w ∈ P.take (c + 1) ++ (interior Qp).reverse := by
    intro w hw hwY
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    have hkb : k ≤ b := hbmax k hk hwY
    have hkl : k < (P.take (c + 1)).length := by rw [List.length_take]; omega
    have hget : (P.take (c + 1))[k]'hkl = P[k]'hk := by simp
    exact List.mem_append_left _ (hget ▸ List.getElem_mem hkl)
  ext e
  constructor
  · rintro ⟨u, hu, w, hw, rfl, hadj, huY, hwY⟩
    exact ⟨u, hto u hu huY, w, hto w hw hwY, rfl, hadj, huY, hwY⟩
  · rintro ⟨u, hu, w, hw, rfl, hadj, huY, hwY⟩
    exact ⟨u, hfrom u hu huY, w, hfrom w hw hwY, rfl, hadj, huY, hwY⟩

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `F` be a smallest connected set off `X ∪ Y` and `P`, with no `Y`-complete vertex, that has
no covering subpath. If there are no positions `0 < a < b` with an attachment of `F` at `a` and a
`Y`-complete vertex at `b`, then we get a contradiction. -/
theorem false_of_minimal_bad_set [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (hno_attach_then_complete : ¬ ∃ (a b : ℕ) (ha : a < P.length) (hb : b < P.length),
        0 < a ∧ a < b ∧ (P[a]'ha) ∈ attachments G F {w : V | w ∈ P} ∧
        VertexComplete G (P[b]'hb) Y) :
    False := by
  classical
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq, hq₁Y, hother, hq₂Y, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hq₁ : p₁ = q₁ := Option.some_injective _ (hhead.symm.trans hPfrom.2.1)
  have hqn : pₙ = qₙ := Option.some_injective _ (hlast.symm.trans hPfrom.2.2)
  subst q₁; subst qₙ
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hp1 : P[1]'(show 1 < P.length by omega) = q₂ := by
    have h := hq₂h
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < P.tail.length by simp only [List.length_tail]; omega)] at h
    simpa using h
  obtain ⟨⟨hFout, hFconn, hFY⟩, hFuncov, -⟩ := hmin
  have hFP : ∀ f ∈ F, f ∉ P := fun f hf => (hFout f hf).2
  have hFXY : ∀ f ∈ F, f ∉ X ∪ Y := fun f hf => (hFout f hf).1
  obtain ⟨v, hvP, hvne, hvY⟩ := hother
  obtain ⟨m, hm, hmv⟩ := List.getElem_of_mem hvP
  have hm0 : m ≠ 0 := by rintro rfl; exact hvne (by rw [← hmv, hp0])
  have hm1 : m ≠ 1 := by rintro rfl; exact hq₂Y (by rw [← hp1, hmv]; exact hvY)
  obtain ⟨b, hblt, ⟨hb', hbY⟩, hbmax'⟩ :=
    exists_greatest (Q := fun k => ∃ h : k < P.length, VertexComplete G (P[k]'h) Y)
      P.length ⟨m, hm, hm, by rw [hmv]; exact hvY⟩
  have hbmax : ∀ k (hk : k < P.length), VertexComplete G (P[k]'hk) Y → k ≤ b :=
    fun k hk h => hbmax' k hk ⟨hk, h⟩
  have hbm : m ≤ b := hbmax m hm (by rw [hmv]; exact hvY)
  have hbn : b ≠ P.length - 1 := by rintro rfl; exact hqₙY (by rw [← hpn]; exact hbY)
  have hbn2 : b < P.length - 1 := by omega
  have hnoatt_lt : ∀ (k : ℕ) (hk : k < P.length), 0 < k → k < b →
      (P[k]'hk) ∉ attachments G F {w : V | w ∈ P} :=
    fun k hk h1 h2 hcon => hno_attach_then_complete ⟨k, b, hk, hb', h1, h2, hcon, hbY⟩
  obtain ⟨hp₁att, c, hclen, hbc, hcatt, hcmin⟩ :=
    exists_first_and_least_after_complete hP hhead hlast hFuncov hbn2 hbmax hnoatt_lt
  have hc2 : 2 ≤ c := by omega
  have hnoatt : ∀ (k : ℕ) (hk : k < P.length), 0 < k → k < c →
      ∀ f ∈ F, ¬ G.Adj (P[k]'hk) f := by
    intro k hk h1 h2 f hf hadj
    rcases Nat.lt_or_ge k b with hlt | hge
    · exact hnoatt_lt k hk h1 hlt ⟨List.getElem_mem hk, f, hf, hadj⟩
    · exact hcmin k hk hge h2 ⟨List.getElem_mem hk, f, hf, hadj⟩
  have hcne : p₁ ≠ (P[c]'hclen) := by
    rw [← hp0]; exact path_ne_of_ne_index hP h0lt hclen (by omega)
  have hcnadj : ¬ G.Adj p₁ (P[c]'hclen) := by
    rw [← hp0]; exact path_not_adj_of_gap hP h0lt hclen (by omega) (by omega)
  obtain ⟨Qp, hQfrom, hQ3, hQint, -, -, -⟩ :=
    exists_path_interior_attached hFconn hcne hcnadj
      (by obtain ⟨-, f, hf, hadj⟩ := hp₁att; exact ⟨f, hf, hadj⟩)
      (by obtain ⟨-, f, hf, hadj⟩ := hcatt; exact ⟨f, hf, hadj⟩)
  have hQfrom' : IsPathFrom G Qp (P[0]'h0lt) (P[c]'hclen) := by rw [hp0]; exact hQfrom
  have hCC : IsHoleList G (P.take (c + 1) ++ (interior Qp).reverse) :=
    isHoleList_slice_through_set hP hFP hclen hc2 hQfrom' hQ3 hQint hnoatt
  have hCY : ∀ w ∈ P.take (c + 1) ++ (interior Qp).reverse, w ∉ Y := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact (hPXY w (List.mem_of_mem_take h)).2
    · exact fun hcon => hFXY _ (hQint _ (List.mem_reverse.mp h)) (Set.mem_union_right _ hcon)
  have hyeq := yEdges_hole_eq_yEdges_path hbc hbmax hQint hFY
  obtain ⟨⟨hoddY, h3Y⟩, -⟩ := odd_completeEdges_of_pseudowheel G hG X Y P hopt.1
  exact false_of_odd_three_le_yEdges_ncard hBerge hYanti hCC hCY (hyeq ▸ hoddY) (hyeq ▸ h3Y)

end PaperLib.PerfectGraph
