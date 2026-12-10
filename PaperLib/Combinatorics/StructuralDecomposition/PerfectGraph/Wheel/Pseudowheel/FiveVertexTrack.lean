/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Segment
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A track with five vertices

This is a form of a lemma on a track `p₁-⋯-p₅` between two complete anticonnected sets, used when
studying optimal pseudowheels. If `p₁` and `p₅` are the only `X`-complete vertices and `p₁, p₃, p₄`
are `Y`-complete, then `p₂` or `p₅` is `Y`-complete.

## Main results

* `vertexComplete_second_or_last_of_five_track`: `p₂` or `p₅` is `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A three-element set has pairwise distinct elements. -/
private theorem triple_distinct {a b c : V} (h : ({a, b, c} : Set V).ncard = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have key : ∀ x y : V, ({x, y} : Set V).ncard ≤ 2 := by
    intro x y
    calc
      ({x, y} : Set V).ncard ≤ ({y} : Set V).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by simp
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have he : ({a, a, c} : Set V) = {a, c} := by ext; simp
    rw [he] at h; exact (by have := key a c; omega)
  · have he : ({a, b, a} : Set V) = {a, b} := by
      ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he] at h; exact (by have := key a b; omega)
  · have he : ({a, b, b} : Set V) = {a, b} := by ext; simp
    rw [he] at h; exact (by have := key a b; omega)

/-- Swapping the first two entries preserves triangle reflections. -/
private theorem reflection_swap12 {G : SimpleGraph V} {a b c x y z : V}
    (h : IsReflectionOfTriangle G a b c x y z) :
    IsReflectionOfTriangle G b a c y x z := by
  classical
  obtain ⟨hA, hB, hd, hc⟩ := h
  have heA : ({a, b, c} : Set V) = {b, a, c} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have heB : ({x, y, z} : Set V) = {y, x, z} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨heA ▸ hA, heB ▸ hB, heA ▸ heB ▸ hd, fun u hu v hv => ?_⟩
  rw [hc u (heA ▸ hu) v (heB ▸ hv)]
  tauto

/-- Swapping the last two entries preserves triangle reflections. -/
private theorem reflection_swap23 {G : SimpleGraph V} {a b c x y z : V}
    (h : IsReflectionOfTriangle G a b c x y z) :
    IsReflectionOfTriangle G a c b x z y := by
  classical
  obtain ⟨hA, hB, hd, hc⟩ := h
  have heA : ({a, b, c} : Set V) = {a, c, b} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have heB : ({x, y, z} : Set V) = {x, z, y} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨heA ▸ hA, heB ▸ hB, heA ▸ heB ▸ hd, fun u hu v hv => ?_⟩
  rw [hc u (heA ▸ hu) v (heB ▸ hv)]
  tauto

/-- Rotating the entries right preserves triangle reflections. -/
private theorem reflection_rotate {G : SimpleGraph V} {a b c x y z : V}
    (h : IsReflectionOfTriangle G a b c x y z) :
    IsReflectionOfTriangle G c a b z x y :=
  reflection_swap12 (reflection_swap23 h)

/-- Rotating the entries left preserves triangle reflections. -/
private theorem reflection_rotate_left {G : SimpleGraph V} {a b c x y z : V}
    (h : IsReflectionOfTriangle G a b c x y z) :
    IsReflectionOfTriangle G b c a y z x :=
  reflection_swap23 (reflection_swap12 h)

/-- Swapping the first and last entries preserves triangle reflections. -/
private theorem reflection_swap13 {G : SimpleGraph V} {a b c x y z : V}
    (h : IsReflectionOfTriangle G a b c x y z) :
    IsReflectionOfTriangle G c b a z y x :=
  reflection_swap12 (reflection_swap23 (reflection_swap12 h))

/-- Six distinct vertices with exactly the cyclic adjacencies form a six-hole. -/
private theorem isHoleList_six (G : SimpleGraph V) (a b c d e f : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hae : ¬ G.Adj a e)
    (hbd : ¬ G.Adj b d) (hbe : ¬ G.Adj b e) (hbf : ¬ G.Adj b f)
    (hce : ¬ G.Adj c e) (hcf : ¬ G.Adj c f) (hdf : ¬ G.Adj d f)
    (hnd : [a, b, c, d, e, f].Nodup) : IsHoleList G [a, b, c, d, e, f] := by
  refine ⟨by simp, hnd, ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [hab, hbc, hcd, hde, hef, hac, had, hae, hbd, hbe, hbf, hce, hcf,
      hdf, hfa.symm, SimpleGraph.adj_comm]

/-- Three pairwise distinct elements in `{p₁, p₃, p₅}` form one of its six permutations. -/
private theorem triple_perm_cases {a₁ a₂ a₃ p₁ p₃ p₅ : V}
    (ha1 : a₁ = p₁ ∨ a₁ = p₃ ∨ a₁ = p₅)
    (ha2 : a₂ = p₁ ∨ a₂ = p₃ ∨ a₂ = p₅)
    (ha3 : a₃ = p₁ ∨ a₃ = p₃ ∨ a₃ = p₅)
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃) :
    (a₁ = p₁ ∧ a₂ = p₃ ∧ a₃ = p₅) ∨
    (a₁ = p₁ ∧ a₂ = p₅ ∧ a₃ = p₃) ∨
    (a₁ = p₃ ∧ a₂ = p₁ ∧ a₃ = p₅) ∨
    (a₁ = p₃ ∧ a₂ = p₅ ∧ a₃ = p₁) ∨
    (a₁ = p₅ ∧ a₂ = p₁ ∧ a₃ = p₃) ∨
    (a₁ = p₅ ∧ a₂ = p₃ ∧ a₃ = p₁) := by
  rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with rfl | rfl | rfl <;>
    rcases ha3 with rfl | rfl | rfl
  all_goals first
    | exact (ha12 rfl).elim
    | exact (ha13 rfl).elim
    | exact (ha23 rfl).elim
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

/-- Reorders a triangle reflection of `{p₁, p₃, p₅}` inside `F` to match `(p₁, p₃, p₅)`. -/
private theorem reflection_ordered_of_perm {G : SimpleGraph V} {F : Set V}
    {p₁ p₃ p₅ a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (hAeq : ({p₁, p₃, p₅} : Set V) = {a₁, a₂, a₃}) (hbF : ({b₁, b₂, b₃} : Set V) ⊆ F)
    (href : IsReflectionOfTriangle Gᶜ a₁ a₂ a₃ b₁ b₂ b₃) :
    ∃ c₁ c₃ c₅, ({c₁, c₃, c₅} : Set V) ⊆ F ∧ IsReflectionOfTriangle Gᶜ p₁ p₃ p₅ c₁ c₃ c₅ := by
  have hmem : ∀ a ∈ ({a₁, a₂, a₃} : Set V), a = p₁ ∨ a = p₃ ∨ a = p₅ := fun a ha => by
    have : a ∈ ({p₁, p₃, p₅} : Set V) := hAeq.symm ▸ ha
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  obtain ⟨ha12, ha13, ha23⟩ := triple_distinct href.1.1
  have hperm := triple_perm_cases (hmem a₁ (by simp)) (hmem a₂ (by simp)) (hmem a₃ (by simp))
    ha12 ha13 ha23
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨b₁, b₂, b₃, hbF, href⟩
  · exact ⟨b₁, b₃, b₂, fun z hz => hbF (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto),
      reflection_swap23 href⟩
  · exact ⟨b₂, b₁, b₃, fun z hz => hbF (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto),
      reflection_swap12 href⟩
  · exact ⟨b₃, b₁, b₂, fun z hz => hbF (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto),
      reflection_rotate href⟩
  · exact ⟨b₂, b₃, b₁, fun z hz => hbF (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto),
      reflection_rotate_left href⟩
  · exact ⟨b₃, b₂, b₁, fun z hz => hbF (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto),
      reflection_swap13 href⟩

/-- Under the five-track hypotheses with `p₂, p₅` not `Y`-complete, every vertex of
`F = X ∪ Y ∪ {p₂, p₄}` has at most one complement-neighbour in `A = {p₁, p₃, p₅}`. -/
private theorem five_track_ncard_le_one {G : SimpleGraph V} {X Y : Set V}
    {p₁ p₂ p₃ p₄ p₅ : V}
    (hp12 : G.Adj p₁ p₂) (hp23 : G.Adj p₂ p₃) (hp34 : G.Adj p₃ p₄) (hp45 : G.Adj p₄ p₅)
    (hX15 : VertexComplete G p₁ X ∧ VertexComplete G p₅ X)
    (hY1 : VertexComplete G p₁ Y) (hY3 : VertexComplete G p₃ Y) :
    ∀ f ∈ X ∪ Y ∪ ({p₂, p₄} : Set V), (Gᶜ.neighborSet f ∩ ({p₁, p₃, p₅} : Set V)).ncard ≤ 1 := by
  intro f hf
  rw [Set.ncard_le_one]
  rintro a ⟨hfa, haA⟩ b ⟨hfb, hbA⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at haA hbA
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with (hfX | hfY) | hf2 | hf4
  · have h : ∀ x, (x = p₁ ∨ x = p₃ ∨ x = p₅) → Gᶜ.Adj f x → x = p₃ := by
      rintro x (rfl | rfl | rfl) hx
      · exact absurd (hX15.1 f hfX).symm hx.2
      · rfl
      · exact absurd (hX15.2 f hfX).symm hx.2
    exact (h a haA hfa).trans (h b hbA hfb).symm
  · have h : ∀ x, (x = p₁ ∨ x = p₃ ∨ x = p₅) → Gᶜ.Adj f x → x = p₅ := by
      rintro x (rfl | rfl | rfl) hx
      · exact absurd (hY1 f hfY).symm hx.2
      · exact absurd (hY3 f hfY).symm hx.2
      · rfl
    exact (h a haA hfa).trans (h b hbA hfb).symm
  · rw [hf2] at hfa hfb
    have h : ∀ x, (x = p₁ ∨ x = p₃ ∨ x = p₅) → Gᶜ.Adj p₂ x → x = p₅ := by
      rintro x (rfl | rfl | rfl) hx
      · exact absurd hp12.symm hx.2
      · exact absurd hp23 hx.2
      · rfl
    exact (h a haA hfa).trans (h b hbA hfb).symm
  · rw [hf4] at hfa hfb
    have h : ∀ x, (x = p₁ ∨ x = p₃ ∨ x = p₅) → Gᶜ.Adj p₄ x → x = p₁ := by
      rintro x (rfl | rfl | rfl) hx
      · rfl
      · exact absurd hp34.symm hx.2
      · exact absurd hp45 hx.2
    exact (h a haA hfa).trans (h b hbA hfb).symm

/-- Builds the triangle `{p₁, p₃, p₅}` and catching set `X ∪ Y ∪ {p₂, p₄}` in `Gᶜ`. -/
private theorem five_track_catches_triangle [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    {p₁ p₂ p₃ p₄ p₅ : V} (hndP : [p₁, p₂, p₃, p₄, p₅].Nodup)
    (hout : ∀ w ∈ [p₁, p₂, p₃, p₄, p₅], w ∉ X ∪ Y)
    (h13 : ¬ G.Adj p₁ p₃) (h14 : ¬ G.Adj p₁ p₄) (h15 : ¬ G.Adj p₁ p₅)
    (h24 : ¬ G.Adj p₂ p₄) (h35 : ¬ G.Adj p₃ p₅)
    (hX2 : ¬ VertexComplete G p₂ X) (hX3 : ¬ VertexComplete G p₃ X)
    (hY2 : ¬ VertexComplete G p₂ Y) (hY5 : ¬ VertexComplete G p₅ Y) :
    let A : Set V := {p₁, p₃, p₅}
    let F : Set V := X ∪ Y ∪ {p₂, p₄}
    IsTriangle Gᶜ A ∧ Catches Gᶜ F A := by
  have := Fintype.ofFinite V
  classical
  have miss : ∀ (z : V) (S : Set V), ¬ VertexComplete G z S → ∃ x ∈ S, ¬ G.Adj z x := by
    intro z S hn; by_contra hc; push Not at hc; exact hn hc
  obtain ⟨x2, hx2X, hp2x2⟩ := miss p₂ X hX2
  obtain ⟨x3, hx3X, hp3x3⟩ := miss p₃ X hX3
  obtain ⟨y2, hy2Y, hp2y2⟩ := miss p₂ Y hY2
  obtain ⟨y5, hy5Y, hp5y5⟩ := miss p₅ Y hY5
  have hne : ∀ (i j : ℕ) (hi : i < 5) (hj : j < 5), i ≠ j →
      ([p₁, p₂, p₃, p₄, p₅][i]'(by simp only [List.length_cons, List.length_nil]; omega)) ≠
      ([p₁, p₂, p₃, p₄, p₅][j]'(by simp only [List.length_cons, List.length_nil]; omega)) :=
    fun i j _ _ hij he => hij (hndP.getElem_inj_iff.mp he)
  have hXp2 : ConnectedSet Gᶜ (X ∪ {p₂}) :=
    connectedSet_union_singleton hXa
      ⟨x2, hx2X, ⟨fun he => (hout p₂ (by simp)) (Or.inl (he ▸ hx2X)), hp2x2⟩⟩
  have hXYp2 : ConnectedSet Gᶜ ((X ∪ {p₂}) ∪ Y) :=
    connectedSet_union hXp2 hYa
      (Or.inr ⟨p₂, Or.inr rfl, y2, hy2Y,
        ⟨fun he => (hout p₂ (by simp)) (Or.inr (he ▸ hy2Y)), hp2y2⟩⟩)
  have hp24c : Gᶜ.Adj p₂ p₄ := ⟨hne 1 3 (by omega) (by omega) (by omega), h24⟩
  have hFc : ConnectedSet Gᶜ (X ∪ Y ∪ {p₂, p₄}) := by
    have h := connectedSet_union_singleton hXYp2 ⟨p₂, Or.inl (Or.inr rfl), hp24c.symm⟩
    simpa [Set.union_assoc, Set.union_left_comm, Set.union_comm, Set.insert_comm p₄ p₂] using h
  have hAcard : ({p₁, p₃, p₅} : Set V).ncard = 3 := by
    have e13 : p₁ ≠ p₃ := hne 0 2 (by omega) (by omega) (by omega)
    have e15 : p₁ ≠ p₅ := hne 0 4 (by omega) (by omega) (by omega)
    have e35 : p₃ ≠ p₅ := hne 2 4 (by omega) (by omega) (by omega)
    simp [e13, e15, e35]
  have hAtri : IsTriangle Gᶜ ({p₁, p₃, p₅} : Set V) := by
    refine ⟨hAcard, fun a ha b hb hab => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals simp_all [SimpleGraph.adj_comm]
  have hdisj : Disjoint (X ∪ Y ∪ ({p₂, p₄} : Set V)) {p₁, p₃, p₅} := by
    refine Set.disjoint_left.mpr fun z hz hzA => ?_
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hz hzA
    rcases hz with (hX | hY) | rfl | rfl <;> rcases hzA with rfl | rfl | rfl
    all_goals simp_all
  have hcatchAdj : ∀ a ∈ ({p₁, p₃, p₅} : Set V), ∃ f ∈ X ∪ Y ∪ ({p₂, p₄} : Set V), Gᶜ.Adj a f := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with ha | ha | ha
    · rw [ha]; exact ⟨p₄, by simp, ⟨hne 0 3 (by omega) (by omega) (by omega), h14⟩⟩
    · rw [ha]
      exact ⟨x3, by simp [hx3X], ⟨fun he => (hout p₃ (by simp)) (Or.inl (he ▸ hx3X)), hp3x3⟩⟩
    · rw [ha]
      exact ⟨y5, by simp [hy5Y], ⟨fun he => (hout p₅ (by simp)) (Or.inr (he ▸ hy5Y)), hp5y5⟩⟩
  exact ⟨hAtri, hAtri, hFc, hdisj, hcatchAdj⟩

/-- A vertex `c₃ ∈ X` adjacent to `p₁` and `p₅` and nonadjacent to `p₂, p₃, p₄` closes the
five-vertex track into an odd wheel with hub `Y`, contradicting `InF7 G`. -/
private theorem false_of_six_cycle_oddWheel {G : SimpleGraph V} (hG : InF7 G) {X Y : Set V}
    (hXY : Disjoint X Y) (hYne : Y.Nonempty) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    {p₁ p₂ p₃ p₄ p₅ c₃ : V} (hndP : [p₁, p₂, p₃, p₄, p₅].Nodup)
    (hout : ∀ w ∈ [p₁, p₂, p₃, p₄, p₅], w ∉ X ∪ Y) (hc3X : c₃ ∈ X)
    (hp12 : G.Adj p₁ p₂) (hp23 : G.Adj p₂ p₃) (hp34 : G.Adj p₃ p₄) (hp45 : G.Adj p₄ p₅)
    (hp5c3 : G.Adj p₅ c₃) (hp1c3 : G.Adj p₁ c₃)
    (h13 : ¬ G.Adj p₁ p₃) (h14 : ¬ G.Adj p₁ p₄) (h15 : ¬ G.Adj p₁ p₅)
    (h24 : ¬ G.Adj p₂ p₄) (hp2p5n : ¬ G.Adj p₂ p₅) (hp2c3n : ¬ G.Adj p₂ c₃)
    (h35 : ¬ G.Adj p₃ p₅) (hp3c3n : ¬ G.Adj p₃ c₃) (hp4c3n : ¬ G.Adj p₄ c₃)
    (hp13 : p₁ ≠ p₃) (hY1 : VertexComplete G p₁ Y) (hY3 : VertexComplete G p₃ Y)
    (hY4 : VertexComplete G p₄ Y) (hY2 : ¬ VertexComplete G p₂ Y)
    (hY5 : ¬ VertexComplete G p₅ Y) : False := by
  have hc3notP : c₃ ∉ [p₁, p₂, p₃, p₄, p₅] := fun hcP => (hout c₃ hcP) (Or.inl hc3X)
  have hnd6 : [p₁, p₂, p₃, p₄, p₅, c₃].Nodup := by
    have ha : ([p₁, p₂, p₃, p₄, p₅] ++ [c₃]).Nodup := by
      refine List.nodup_append.mpr ⟨hndP, by simp, fun x hx y hy hxy => ?_⟩
      rw [List.mem_singleton] at hy; subst y; exact hc3notP (hxy ▸ hx)
    simpa using ha
  let C : List V := [p₁, p₂, p₃, p₄, p₅, c₃]
  have hholeC : IsHoleList G C :=
    isHoleList_six G p₁ p₂ p₃ p₄ p₅ c₃ hp12 hp23 hp34 hp45 hp5c3 hp1c3.symm
      h13 h14 h15 h24 hp2p5n hp2c3n h35 hp3c3n hp4c3n hnd6
  have hCnotY : ∀ z ∈ C, z ∉ Y := by
    intro z hzC hzY
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hzC
    rcases hzC with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hout z (by simp)) (Or.inr hzY)
    · exact (hout z (by simp)) (Or.inr hzY)
    · exact (hout z (by simp)) (Or.inr hzY)
    · exact (hout z (by simp)) (Or.inr hzY)
    · exact (hout z (by simp)) (Or.inr hzY)
    · exact Set.disjoint_left.mp hXY hc3X hzY
  have hp14 : p₁ ≠ p₄ := fun he => by
    have he' : ([p₁, p₂, p₃, p₄, p₅][0]'(by simp)) = ([p₁, p₂, p₃, p₄, p₅][3]'(by simp)) := by
      simpa using he
    have := hndP.getElem_inj_iff.mp he'; omega
  have hwheel : IsWheel G C Y := by
    refine ⟨hholeC, by simp [C, holeLength], hYne, hYa, hCnotY,
      p₁, c₃, p₃, p₄, ?_, ?_, ?_, ?_,
      ⟨hp1c3, hY1, hcompl hc3X⟩, ⟨hp34, hY3, hY4⟩,
      hp13, hp14, fun he => hc3notP (by simp [he]), fun he => hc3notP (by simp [he])⟩
    all_goals simp [C]
  have hseg : IsSegment G C Y [p₃, p₄] := by
    have htake : (C.rotate 2).take 2 = [p₃, p₄] := by simp [C]
    rw [← htake]
    apply isSegment_of_run hholeC (k := 2) (L := 2) (by omega) (by simp [C])
    · intro t ht; interval_cases t
      · exact ⟨p₃, by simp [C], hY3⟩
      · exact ⟨p₄, by simp [C], hY4⟩
    · rintro ⟨z, hz, hzY⟩
      exact hY5 ((by simpa [C] using hz.symm : z = p₅) ▸ hzY)
    · rintro ⟨z, hz, hzY⟩
      exact hY2 ((by simpa [C] using hz.symm : z = p₂) ▸ hzY)
  exact hG.2.1 ⟨C, Y, hwheel, [p₃, p₄], hseg, ⟨0, by simp [pathLength]⟩⟩

/-- A reflection `(c₁, c₃, c₅)` of `(p₁, p₃, p₅)` inside `X ∪ Y ∪ {p₂, p₄}` forces `c₁ = p₄`,
`c₃ ∈ X`, and `c₅ = p₂`, producing an odd wheel on `[p₁, p₂, p₃, p₄, p₅, c₃]`. -/
private theorem false_of_five_track_reflection {G : SimpleGraph V} (hG : InF7 G) {X Y : Set V}
    (hXY : Disjoint X Y) (hYne : Y.Nonempty) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    {p₁ p₂ p₃ p₄ p₅ c₁ c₃ c₅ : V} (hndP : [p₁, p₂, p₃, p₄, p₅].Nodup)
    (hout : ∀ w ∈ [p₁, p₂, p₃, p₄, p₅], w ∉ X ∪ Y)
    (hp12 : G.Adj p₁ p₂) (hp23 : G.Adj p₂ p₃) (hp34 : G.Adj p₃ p₄) (hp45 : G.Adj p₄ p₅)
    (h13 : ¬ G.Adj p₁ p₃) (h14 : ¬ G.Adj p₁ p₄) (h15 : ¬ G.Adj p₁ p₅)
    (h24 : ¬ G.Adj p₂ p₄) (h35 : ¬ G.Adj p₃ p₅)
    (hX15 : VertexComplete G p₁ X ∧ VertexComplete G p₅ X)
    (hY1 : VertexComplete G p₁ Y) (hY3 : VertexComplete G p₃ Y) (hY4 : VertexComplete G p₄ Y)
    (hY2 : ¬ VertexComplete G p₂ Y) (hY5 : ¬ VertexComplete G p₅ Y)
    (hcF : ({c₁, c₃, c₅} : Set V) ⊆ X ∪ Y ∪ {p₂, p₄})
    (href' : IsReflectionOfTriangle Gᶜ p₁ p₃ p₅ c₁ c₃ c₅) : False := by
  obtain ⟨hAtri', hBtri', hABdisj, hcross⟩ := href'
  have hc1F : c₁ ∈ X ∪ Y ∪ ({p₂, p₄} : Set V) := hcF (by simp)
  have hc3F : c₃ ∈ X ∪ Y ∪ ({p₂, p₄} : Set V) := hcF (by simp)
  have hc5F : c₅ ∈ X ∪ Y ∪ ({p₂, p₄} : Set V) := hcF (by simp)
  have hp1c1c : Gᶜ.Adj p₁ c₁ := (hcross p₁ (by simp) c₁ (by simp)).mpr (by simp)
  have hp3c3c : Gᶜ.Adj p₃ c₃ := (hcross p₃ (by simp) c₃ (by simp)).mpr (by simp)
  have hp5c5c : Gᶜ.Adj p₅ c₅ := (hcross p₅ (by simp) c₅ (by simp)).mpr (by simp)
  have hc1eq : c₁ = p₄ := by
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc1F
    rcases hc1F with (hcX | hcY) | rfl | hc4
    · exact absurd (hX15.1 c₁ hcX) hp1c1c.2
    · exact absurd (hY1 c₁ hcY) hp1c1c.2
    · exact absurd hp12 hp1c1c.2
    · exact hc4
  have hc3X : c₃ ∈ X := by
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc3F
    rcases hc3F with (hcX | hcY) | rfl | rfl
    · exact hcX
    · exact absurd (hY3 c₃ hcY) hp3c3c.2
    · exact absurd hp23.symm hp3c3c.2
    · exact absurd hp34 hp3c3c.2
  have hc5case : c₅ ∈ Y ∨ c₅ = p₂ := by
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hc5F
    rcases hc5F with (hcX | hcY) | hc2 | rfl
    · exact absurd (hX15.2 c₅ hcX) hp5c5c.2
    · exact Or.inl hcY
    · exact Or.inr hc2
    · exact absurd hp45.symm hp5c5c.2
  have hc135 := triple_distinct hBtri'.1
  have hc1c5c : Gᶜ.Adj c₁ c₅ := hBtri'.2 c₁ (by simp) c₅ (by simp) hc135.2.1
  have hc5eq : c₅ = p₂ := hc5case.elim (fun hc5Y => absurd (hY4 c₅ hc5Y) (hc1eq ▸ hc1c5c).2) id
  have hp135 := triple_distinct hAtri'.1
  have hp1c3c : ¬ Gᶜ.Adj p₁ c₃ := by
    rw [hcross p₁ (by simp) c₃ (by simp)]
    rintro (⟨-, h31⟩ | ⟨h13', -⟩ | ⟨h15', -⟩)
    · exact hc135.1 h31.symm
    · exact hp135.1 h13'
    · exact hp135.2.1 h15'
  have hp5c3c : ¬ Gᶜ.Adj p₅ c₃ := by
    rw [hcross p₅ (by simp) c₃ (by simp)]
    rintro (⟨h51, -⟩ | ⟨h53, -⟩ | ⟨-, h35'⟩)
    · exact hp135.2.1 h51.symm
    · exact hp135.2.2 h53.symm
    · exact hc135.2.2 h35'
  have hp1c3 : G.Adj p₁ c₃ := by
    by_contra hn
    refine hp1c3c ⟨fun he => ?_, hn⟩
    have hpB : p₁ ∈ ({c₁, c₃, c₅} : Set V) := by rw [he]; simp
    exact Set.disjoint_left.mp hABdisj (by simp) hpB
  have hp5c3 : G.Adj p₅ c₃ := by
    by_contra hn
    refine hp5c3c ⟨fun he => ?_, hn⟩
    have hpB : p₅ ∈ ({c₁, c₃, c₅} : Set V) := by rw [he]; simp
    exact Set.disjoint_left.mp hABdisj (by simp) hpB
  have hc5c3c : Gᶜ.Adj c₅ c₃ := hBtri'.2 c₅ (by simp) c₃ (by simp) hc135.2.2.symm
  have hc1c3c : Gᶜ.Adj c₁ c₃ := hBtri'.2 c₁ (by simp) c₃ (by simp) hc135.1
  have hp2p5n : ¬ G.Adj p₂ p₅ := by simpa [hc5eq, SimpleGraph.adj_comm] using hp5c5c.2
  have hp2c3n : ¬ G.Adj p₂ c₃ := by simpa [hc5eq] using hc5c3c.2
  have hp4c3n : ¬ G.Adj p₄ c₃ := by simpa [hc1eq] using hc1c3c.2
  exact false_of_six_cycle_oddWheel hG hXY hYne hYa hcompl hndP hout hc3X hp12 hp23 hp34 hp45
    hp5c3 hp1c3 h13 h14 h15 h24 hp2p5n hp2c3n h35 hp3c3c.2 hp4c3n hp135.1 hY1 hY3 hY4 hY2 hY5

/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other. Let `p₁, …, p₅` form a track off `X ∪ Y` in which `p₁p₃`, `p₁p₄`, `p₁p₅`, `p₂p₄` and `p₃p₅`
are not edges. Suppose `p₁` and `p₅` are `X`-complete, `p₂, p₃, p₄` are not, and `p₁, p₃, p₄` are
`Y`-complete. Then `p₂` or `p₅` is `Y`-complete. -/
theorem vertexComplete_second_or_last_of_five_track [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X
    Y : Set V)
    (hXY : Disjoint X Y) (hYne : Y.Nonempty)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p₁ p₂ p₃ p₄ p₅ : V)
    (htrack : IsTrackList G [p₁, p₂, p₃, p₄, p₅])
    (hout : ∀ w ∈ [p₁, p₂, p₃, p₄, p₅], w ∉ X ∪ Y)
    (hind : ¬ G.Adj p₁ p₃ ∧ ¬ G.Adj p₁ p₄ ∧ ¬ G.Adj p₁ p₅ ∧
      ¬ G.Adj p₂ p₄ ∧ ¬ G.Adj p₃ p₅)
    (hX15 : VertexComplete G p₁ X ∧ VertexComplete G p₅ X)
    (hX234 : ¬ VertexComplete G p₂ X ∧ ¬ VertexComplete G p₃ X ∧
      ¬ VertexComplete G p₄ X)
    (hY1 : VertexComplete G p₁ Y) (hY3 : VertexComplete G p₃ Y)
    (hY4 : VertexComplete G p₄ Y) :
    VertexComplete G p₂ Y ∨ VertexComplete G p₅ Y := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hY2, hY5⟩ := hcon
  obtain ⟨h13, h14, h15, h24, h35⟩ := hind
  obtain ⟨hX2, hX3, -⟩ := hX234
  obtain ⟨-, hndP, hadjT⟩ := htrack
  have hp12 : G.Adj p₁ p₂ := by simpa using hadjT 0 (by simp)
  have hp23 : G.Adj p₂ p₃ := by simpa using hadjT 1 (by simp)
  have hp34 : G.Adj p₃ p₄ := by simpa using hadjT 2 (by simp)
  have hp45 : G.Adj p₄ p₅ := by simpa using hadjT 3 (by simp)
  obtain ⟨hAtri, hcatches⟩ :=
    five_track_catches_triangle hXa hYa hndP hout h13 h14 h15 h24 h35 hX2 hX3 hY2 hY5
  have hbound := five_track_ncard_le_one hp12 hp23 hp34 hp45 hX15 hY1 hY3
  rcases reflection_or_two_neighbours_of_catches Gᶜ (inF7_compl.mpr hG)
      {p₁, p₃, p₅} hAtri (X ∪ Y ∪ {p₂, p₄}) hcatches with
    ⟨a₁, a₂, a₃, b₁, b₂, b₃, hAeq, hbF, href⟩ | ⟨f, hf, h2⟩
  · obtain ⟨c₁, c₃, c₅, hcF, href'⟩ := reflection_ordered_of_perm hAeq hbF href
    exact false_of_five_track_reflection hG hXY hYne hYa hcompl hndP hout
      hp12 hp23 hp34 hp45 h13 h14 h15 h24 h35 hX15 hY1 hY3 hY4 hY2 hY5 hcF href'
  · have := hbound f hf; omega

end PaperLib.PerfectGraph
