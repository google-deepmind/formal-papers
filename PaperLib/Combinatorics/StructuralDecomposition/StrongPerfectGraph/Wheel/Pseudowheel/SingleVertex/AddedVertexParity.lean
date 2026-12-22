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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.OddCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.LastCompleteIndex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.PenultimateIndex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.OddEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.PenultimateVertex
import Mathlib.Tactic.TypeStar

/-!
# Parity with an added vertex

One use of the odd edge count theorem in the single vertex step has more structure than the general
result. Its second anticonnected set is `B ∪ {v}`, where `B` is complete to the first set `A`. This
file states that special case.

## Main definitions

* `EvenEdgePathData`: a path with an even number of complete edges

## Main results

* `false_of_even_edges_with_added_vertex`: the special case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- For fixed `X`, `Y` and `z`, an odd path `p₁-⋯-pₙ` of length more than one, off `X`, `Y` and `z`,
such that `p₁` is `X`-complete, `pₙ` is the only `Y`-complete vertex, `z` has no neighbour on the
path, and the number of `X`-complete edges is even. -/
private structure EvenEdgePathData (G : SimpleGraph V) (X Y : Set V) (z : V) where
  /-- The odd induced path in `G` from `p₁` to `pₙ` avoiding `X`, `Y`, and `z`. -/
  p : List V
  /-- The first vertex of the path `p`, which is complete to `X`. -/
  p₁ : V
  /-- The last vertex of the path `p`, which is the unique `Y`-complete vertex of `p`. -/
  pₙ : V
  hp : IsPathFrom G p p₁ pₙ
  hodd : Odd (pathLength p)
  hlong : 1 < pathLength p
  houtX : ∀ w ∈ p, w ∉ X
  houtY : ∀ w ∈ p, w ∉ Y
  hp₁X : VertexComplete G p₁ X
  hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ)
  hzP : z ∉ p
  hzanti : VertexAnticomplete G z {w : V | w ∈ p}
  heven : Even {e : Sym2 V | ∃ u ∈ p, ∃ w ∈ p,
    e = s(u, w) ∧ EdgeComplete G X u w}.ncard

/-- Truncating an `EvenEdgePathData` at a positive even last `X`-complete index `m ≤ p.length - 3`
produces a strictly shorter `EvenEdgePathData`. -/
private theorem shorter_evenEdgePathData_of_pos_max {G : SimpleGraph V} {X Y : Set V} {z : V}
    (c : EvenEdgePathData G X Y z) {m : ℕ} (hm : m < c.p.length) (hmpos : 0 < m)
    (hmle : m ≤ c.p.length - 3) (hmEven : Even m) (hmX : VertexComplete G (c.p[m]'hm) X)
    (hmax : ∀ (k : ℕ) (hk : k < c.p.length), VertexComplete G (c.p[k]'hk) X → k ≤ m) :
    ∃ d : EvenEdgePathData G X Y z, d.p.length < c.p.length := by
  have hpos : 0 < c.p.length := path_length_pos c.hp.1
  have hpLast : c.p[c.p.length - 1]'(by omega) = c.pₙ := getElem_last_of_getLast? c.hp.2.2 hpos
  let t : List V := (c.p.drop m).take ((c.p.length - 1) - m + 1)
  have htFrom : IsPathFrom G t (c.p[m]'hm) c.pₙ := by
    have h := isPathFrom_slice c.hp.1 (by omega : m < c.p.length - 1) (by omega)
    simpa [t, hpLast] using h
  have htlen : t.length = (c.p.length - 1) - m + 1 :=
    length_slice c.p (by omega) (by omega)
  have htplen : pathLength t = pathLength c.p - m := by
    rw [pathLength.eq_1, htlen, pathLength.eq_1]; omega
  have htodd : Odd (pathLength t) := by
    obtain ⟨r, hr⟩ := c.hodd
    obtain ⟨s, hs⟩ := hmEven
    have hpl := pathLength.eq_1 c.p
    refine ⟨r - s, by rw [htplen, hr, hs]; omega⟩
  have htsub : ∀ w ∈ t, w ∈ c.p := fun w hw => List.drop_subset _ _ (List.take_subset _ _ hw)
  have htXuniq : ∀ w ∈ t, (VertexComplete G w X ↔ w = c.p[m]'hm) := by
    intro w hw
    obtain ⟨k, hk, hmk, -, hkw⟩ := (mem_slice_iff c.p (by omega) (by omega)).mp hw
    refine ⟨fun hwX => ?_, by rintro rfl; exact hmX⟩
    have hkm := hmax k hk (hkw ▸ hwX)
    have hkeq : k = m := by omega
    subst hkeq; exact hkw.symm
  have htEdgesEmpty : {e : Sym2 V | ∃ u ∈ t, ∃ w ∈ t,
      e = s(u, w) ∧ EdgeComplete G X u w} = ∅ := by
    ext e
    refine ⟨?_, by simp⟩
    rintro ⟨u, hu, w, hw, rfl, hE⟩
    rw [(htXuniq u hu).mp hE.2.1, (htXuniq w hw).mp hE.2.2] at hE
    exact G.irrefl hE.1
  exact ⟨⟨t, c.p[m]'hm, c.pₙ, htFrom, htodd,
    by rw [htplen, pathLength.eq_1]; omega,
    fun w hw => c.houtX w (htsub w hw),
    fun w hw => c.houtY w (htsub w hw),
    hmX,
    fun w hw => c.hYuniq w (htsub w hw),
    fun hz => c.hzP (htsub z hz),
    fun w hw => c.hzanti w (htsub w hw),
    by rw [htEdgesEmpty]; simp⟩, by dsimp only; omega⟩

/-- In a shortest `EvenEdgePathData` when `Y` contains a vertex `y₀` not complete to `X`, the
first vertex `c.p₁` is the unique `X`-complete vertex on `c.p`. -/
private theorem minimal_config_first_unique [Finite V]
    (G : SimpleGraph V) (hG : InF7 G)
    (X Y : Set V) (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (y₀ : V) (hy₀Y : y₀ ∈ Y) (hy₀X : ¬ VertexComplete G y₀ X)
    (z : V) (hzXY : z ∉ X ∪ Y) (hzXYcomp : VertexComplete G z (X ∪ Y))
    (c : EvenEdgePathData G X Y z)
    (hmin : ∀ d : EvenEdgePathData G X Y z, d.p.length < c.p.length → False) :
    ∀ w ∈ c.p, (VertexComplete G w X ↔ w = c.p₁) := by
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hpₙmem : c.pₙ ∈ c.p := List.mem_of_mem_getLast? c.hp.2.2
  have hzX : VertexComplete G z X := fun x hx => hzXYcomp x (Or.inl hx)
  have hpₙX : ¬ VertexComplete G c.pₙ X := fun hcomplete =>
    Nat.not_odd_iff_even.mpr c.heven
      (odd_complete_edges_of_complete_ends G hBerge X hXa c.p c.p₁ c.pₙ c.hp c.hodd c.houtX
        c.hp₁X hcomplete z hzX c.hzanti)
  have hlen3 : 3 ≤ c.p.length := by have := c.hlong; rw [pathLength.eq_1] at this; omega
  let pn1 : V := c.p[c.p.length - 2]'(by omega)
  have hlast1 : c.p.dropLast.getLast? = some pn1 := dropLast_getLast?_eq c.p (by omega)
  have hy₀notX : y₀ ∉ X := fun hyX => Set.disjoint_left.mp hXY hyX hy₀Y
  have miss_of_not_complete : ∀ {u : V}, ¬ VertexComplete G u X → ∃ x ∈ X, ¬ G.Adj u x :=
    fun hu => by by_contra hnone; push Not at hnone; exact hu hnone
  have hpₙy₀ : G.Adj c.pₙ y₀ := (c.hYuniq c.pₙ hpₙmem).mpr rfl y₀ hy₀Y
  have hpn1X : ¬ VertexComplete G pn1 X :=
    penultimate_not_complete G hG c.p c.p₁ pn1 c.pₙ c.hp.1 c.hlong c.hp.2.1 c.hp.2.2 hlast1
      X Y c.houtX c.houtY hXa hYa c.hp₁X c.hYuniq z hzXY c.hzP hzXYcomp c.hzanti y₀ hy₀Y
      hy₀notX (miss_of_not_complete hpₙX) (miss_of_not_complete hy₀X) hpₙy₀
  have hpos : 0 < c.p.length := path_length_pos c.hp.1
  have hp₀ : c.p[0]'hpos = c.p₁ := getElem_zero_of_head? c.hp.2.1 hpos
  obtain ⟨m, hm, hmX, hmax⟩ := exists_max_complete_index G X c.p hpos (hp₀ ▸ c.hp₁X)
  have hpLast : c.p[c.p.length - 1]'(by omega) = c.pₙ := getElem_last_of_getLast? c.hp.2.2 hpos
  have hmle : m ≤ c.p.length - 3 := by
    have hmNotLast : m ≠ c.p.length - 1 := fun heq => hpₙX (by rw [← hpLast]; simpa [heq] using hmX)
    have hmNotPen : m ≠ c.p.length - 2 := fun heq => hpn1X (by simpa [pn1, heq] using hmX)
    omega
  have hmEven : Even m :=
    max_complete_index_even_of_even_edges G hBerge X hXa c.p c.p₁ c.hp.1 c.hp.2.1 c.houtX
      c.hp₁X m hm hmX hmax z hzX c.hzanti c.heven
  have hmzero : m = 0 := by
    by_contra hmne
    obtain ⟨d, hdlt⟩ :=
      shorter_evenEdgePathData_of_pos_max c hm (Nat.pos_of_ne_zero hmne) hmle hmEven hmX hmax
    exact hmin d hdlt
  intro w hw
  refine ⟨fun hwX => ?_, by rintro rfl; exact c.hp₁X⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have hk0 : k = 0 := by have := hmax k hk hwX; omega
  subst hk0; exact hp₀

/-- When `X = {a}` is a singleton and `y₀ ∈ Y` is not `X`-complete, no `EvenEdgePathData` exists. -/
private theorem singleton_first_side_absurd [Finite V]
    (G : SimpleGraph V) (hG : InF7 G)
    (X Y : Set V) (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (y₀ : V) (hy₀Y : y₀ ∈ Y) (hy₀X : ¬ VertexComplete G y₀ X)
    (z : V) (hzXY : z ∉ X ∪ Y) (hzXYcomp : VertexComplete G z (X ∪ Y))
    (a : V) (hXeq : X = {a})
    (c : EvenEdgePathData G X Y z) : False := by
  classical
  subst X
  let BadLength : ℕ → Prop := fun n =>
    ∃ d : EvenEdgePathData G ({a} : Set V) Y z, d.p.length = n
  have hex : ∃ n, BadLength n := ⟨c.p.length, c, rfl⟩
  let n : ℕ := Nat.find hex
  obtain ⟨d, hdlen⟩ := Nat.find_spec hex
  have hmin : ∀ e : EvenEdgePathData G ({a} : Set V) Y z, e.p.length < d.p.length → False :=
    fun e he => (Nat.find_min hex (by simpa [n, hdlen] using he)) ⟨e, rfl⟩
  have huniq := minimal_config_first_unique G hG ({a} : Set V) Y hXY hXa hYa
    y₀ hy₀Y hy₀X z hzXY hzXYcomp d hmin
  have haP : a ∉ d.p := fun ha => d.houtX a ha rfl
  have haY : a ∉ Y := fun ha => Set.disjoint_left.mp hXY rfl ha
  have hza : G.Adj z a := hzXYcomp a (Or.inl rfl)
  have hp₁a : G.Adj a d.p₁ := (d.hp₁X a rfl).symm
  have haother : ∀ w ∈ d.p, w ≠ d.p₁ → ¬ G.Adj a w := fun w hw hwne haw =>
    hwne ((huniq w hw).mp fun x hx => (Set.mem_singleton_iff.mp hx) ▸ haw.symm)
  have haPath : IsPathFrom G (a :: d.p) a d.pₙ := isPathFrom_cons d.hp hp₁a haP haother
  have hznotAPath : z ∉ a :: d.p := by
    simp only [List.mem_cons, not_or]
    exact ⟨fun hzaeq => hzXY (Or.inl hzaeq), d.hzP⟩
  have hzother : ∀ w ∈ a :: d.p, w ≠ a → ¬ G.Adj z w := fun w hw hwne =>
    (List.mem_cons.mp hw).elim (fun h => (hwne h).elim) (d.hzanti w)
  have hbig : IsPathFrom G (z :: a :: d.p) z d.pₙ :=
    isPathFrom_cons haPath hza hznotAPath hzother
  have hbigodd : Odd (pathLength (z :: a :: d.p)) := by
    obtain ⟨r, hr⟩ := d.hodd
    have hdlen := pathLength.eq_1 d.p
    refine ⟨r + 1, by rw [pathLength.eq_1]; simp only [List.length_cons]; omega⟩
  have hbiglong : 3 < pathLength (z :: a :: d.p) := by
    have hdlong := d.hlong
    rw [pathLength.eq_1] at hdlong ⊢; simp only [List.length_cons]; omega
  have hbigY : Y ⊆ {w : V | w ∈ z :: a :: d.p}ᶜ := fun y hy hybig => by
    simp only [List.mem_cons] at hybig
    rcases hybig with rfl | rfl | hyp
    · exact hzXY (Or.inr hy)
    · exact haY hy
    · exact d.houtY y hyp hy
  have hzY : VertexComplete G z Y := fun y hy => hzXYcomp y (Or.inr hy)
  have hpₙY : VertexComplete G d.pₙ Y :=
    (d.hYuniq d.pₙ (List.mem_of_mem_getLast? d.hp.2.2)).mpr rfl
  rcases complete_edge_or_short_of_odd_path G hG.1.1 (z :: a :: d.p) z d.pₙ hbig hbigodd
      Y hbigY hYa hzY hpₙY with ⟨u, hu, w, hw, hE⟩ | hshort
  · have complete_vertex : ∀ q ∈ z :: a :: d.p, VertexComplete G q Y → q = z ∨ q = d.pₙ := by
      intro q hq hqY
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hqp
      · exact Or.inl rfl
      · exact (hy₀X fun x hx => (Set.mem_singleton_iff.mp hx) ▸ (hqY y₀ hy₀Y).symm).elim
      · exact Or.inr ((d.hYuniq q hqp).mp hqY)
    rcases complete_vertex u hu hE.2.1 with rfl | rfl <;>
      rcases complete_vertex w hw hE.2.2 with rfl | rfl
    · exact G.irrefl hE.1
    · exact d.hzanti d.pₙ (List.mem_of_mem_getLast? d.hp.2.2) hE.1
    · exact d.hzanti d.pₙ (List.mem_of_mem_getLast? d.hp.2.2) hE.1.symm
    · exact G.irrefl hE.1
  · omega

/-- Let `G` be in `F₇`, let `A` and `B` be disjoint nonempty anticonnected sets complete to each
other, and let `v ∉ A ∪ B` be complete to neither `A` nor `B`, such that `B ∪ {v}` and `A ∪ B ∪ {v}`
are anticonnected. Let `p` be an odd path off `A`, `B` and `v`, with `p₁` complete to `A` and `pₙ`
the only vertex complete to `B ∪ {v}`. Let `z` be complete to `A ∪ B ∪ {v}` with no neighbour on
`p`. Then `p` cannot have an even number of `A`-complete edges. -/
theorem false_of_even_edges_with_added_vertex [Finite V]
    (G : SimpleGraph V) (hG : InF7 G)
    (A B : Set V) (hAB : Disjoint A B) (hAne : A.Nonempty)
    (hAa : AnticonnectedSet G A)
    (v : V) (hvAB : v ∉ A ∪ B)
    (hvA : ¬ VertexComplete G v A)
    (hBvanti : AnticonnectedSet G (B ∪ {v}))
    (hABvanti : AnticonnectedSet G (A ∪ (B ∪ {v})))
    (p : List V) (p₁ pₙ : V) (hp : IsPathList G p)
    (hodd : Odd (pathLength p)) (hlen : 1 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hpA : ∀ w ∈ p, w ∉ A) (hpB : ∀ w ∈ p, w ∉ B)
    (hpv : v ∉ p)
    (hp₁A : VertexComplete G p₁ A)
    (hBvuniq : ∀ w ∈ p, (VertexComplete G w (B ∪ {v}) ↔ w = pₙ))
    (z : V) (hzABv : z ∉ A ∪ (B ∪ {v})) (hzP : z ∉ p)
    (hzABvComplete : VertexComplete G z (A ∪ (B ∪ {v})))
    (hzanti : VertexAnticomplete G z {w : V | w ∈ p})
    (heven : Even {e : Sym2 V | ∃ u ∈ p, ∃ w ∈ p,
        e = s(u, w) ∧ EdgeComplete G A u w}.ncard) : False := by
  classical
  have hpBv : ∀ w ∈ p, w ∉ B ∪ {v} := fun w hw hmem =>
    hmem.elim (hpB w hw) (fun hwv => hpv ((Set.mem_singleton_iff.mp hwv) ▸ hw))
  by_cases hAsub : A.Subsingleton
  · obtain ⟨a, haA⟩ := hAne
    have hAeq : A = {a} := by
      ext x
      exact ⟨fun hx => Set.mem_singleton_iff.mpr (hAsub hx haA),
        fun hx => (Set.mem_singleton_iff.mp hx) ▸ haA⟩
    have hABv : Disjoint A (B ∪ {v}) := Set.disjoint_left.mpr fun x hxA hx =>
      hx.elim (Set.disjoint_left.mp hAB hxA)
        (fun hxv => hvAB (Or.inl ((Set.mem_singleton_iff.mp hxv) ▸ hxA)))
    exact singleton_first_side_absurd G hG A (B ∪ {v}) hABv hAa hBvanti
      v (Or.inr rfl) hvA z hzABv hzABvComplete a hAeq
      ⟨p, p₁, pₙ, ⟨hp, hhead, hlast⟩, hodd, hlen, hpA, hpBv, hp₁A, hBvuniq, hzP, hzanti, heven⟩
  exact Nat.not_odd_iff_even.mpr heven
    (odd_card_completeEdges G hG p p₁ pₙ hp hodd hlen hhead hlast A (B ∪ {v}) hpA hpBv
      hAa hBvanti hABvanti hp₁A hBvuniq z hzABv hzP hzABvComplete hzanti)

end PaperLib.PerfectGraph
