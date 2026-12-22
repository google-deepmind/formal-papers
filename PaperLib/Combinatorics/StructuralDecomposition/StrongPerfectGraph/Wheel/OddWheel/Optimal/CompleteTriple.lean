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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.CompletePairOutside
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.OppositeAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Optimal.FirstTwoOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# Three consecutive complete vertices and a path

Let `(C, Y)` be an odd wheel in a graph in `F₆`, chosen with `Y` maximal and then with as few
`Y`-complete rim edges as possible. The first step of the proof that `G` has a balanced skew
partition shows that no vertex `v` off `C ∪ Y`, not `Y`-complete, has nonadjacent rim neighbours of
opposite wheel parity. This file proves what comes after that step, up to the rebuilding of the
hole. The rim has two segments, so some rim vertices of different parity are not `Y`-complete. The
theorem on complete sets in `F₆` gives a connected set `F` attached to them, and the attachment
theorem, with the first two outcomes excluded, gives three consecutive `Y`-complete rim vertices
`p₁, p₂, p₃` and a path from `p₁` to `p₃` through `F`.

## Main results

* `exists_complete_triple_path`: the triple and the path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Connectivity helpers -/

/-- A walk inside `D` starting in a subset `E` closed under adjacency inside `D` ends in `E`. -/
private theorem walk_stays {G : SimpleGraph V} {D E : Set V}
    (hclosed : ∀ a ∈ E, ∀ b ∈ D, G.Adj a b → b ∈ E)
    {x y : ↥D} (p : (G.induce D).Walk x y) (hx : (x : V) ∈ E) : (y : V) ∈ E := by
  revert hx
  induction p with
  | nil => exact fun h => h
  | @cons a b _ hab _ ih => exact fun ha => ih (hclosed _ ha _ b.property hab)

/-- In a connected set with two distinct vertices, every vertex has a neighbour. -/
private theorem exists_adj_of_connected {G : SimpleGraph V} {S : Set V} (hS : ConnectedSet G S)
    {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : ∃ f ∈ S, G.Adj x f := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p⟩ := hS ⟨x, hx⟩ ⟨y, hy⟩
  have hclosed : ∀ a ∈ ({x} : Set V), ∀ b ∈ S, G.Adj a b → b ∈ ({x} : Set V) := by
    intro a ha b hb hab
    have ha' : a = x := ha
    rw [ha'] at hab
    exact absurd hab (hcon b hb)
  exact hxy (walk_stays hclosed p (rfl : x ∈ ({x} : Set V))).symm

/-- Removing a vertex from a connected set yields a strictly smaller connected component adjacent
to the removed vertex. -/
private theorem shrink [Finite V] {G : SimpleGraph V} {F : Set V} {v w : V}
    (hFconn : ConnectedSet G F) (hvF : v ∈ F) (hwF : w ∈ F) (hwv : w ≠ v) :
    ∃ D : Set V, D ⊆ F ∧ v ∉ D ∧ w ∈ D ∧ ConnectedSet G D ∧
      (∃ d ∈ D, G.Adj v d) ∧ D.ncard < F.ncard := by
  classical
  have hwmem : w ∈ F \ ({v} : Set V) := ⟨hwF, hwv⟩
  obtain ⟨D, hD, hwD⟩ :=
    exists_isComponent_mem G (F \ ({v} : Set V)) hwmem
  have hDsub : D ⊆ F := fun z hz => (hD.1 hz).1
  have hvD : v ∉ D := fun hz => (hD.1 hz).2 rfl
  refine ⟨D, hDsub, hvD, hwD, hD.2.1, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hclosed : ∀ a ∈ D, ∀ b ∈ F, G.Adj a b → b ∈ D := by
      intro a haD b hbF hab
      have hbv : b ≠ v := fun hbe => hcon a haD (hbe ▸ hab.symm)
      have hconn : ConnectedSet G (D ∪ ({b} : Set V)) :=
        connectedSet_union_singleton hD.2.1 ⟨a, haD, hab.symm⟩
      have hsub : D ∪ ({b} : Set V) ⊆ F \ ({v} : Set V) := by
        rintro z (hz | hz)
        · exact hD.1 hz
        · have hzb : z = b := hz
          rw [hzb]
          exact ⟨hbF, hbv⟩
      have heq := hD.2.2 (D ∪ ({b} : Set V)) Set.subset_union_left hsub hconn
      have hbin : b ∈ D ∪ ({b} : Set V) := Set.mem_union_right _ rfl
      rw [heq] at hbin
      exact hbin
    obtain ⟨walk⟩ := hFconn ⟨w, hwF⟩ ⟨v, hvF⟩
    exact hvD (walk_stays hclosed walk hwD)
  · exact Set.ncard_lt_ncard ⟨hDsub, fun hc => hvD (hc hvF)⟩ (Set.toFinite _)

/-! ### The main statement -/

/-- A smallest connected set in `(X ∪ Y)ᶜ` with neighbours at two opposite-parity non-`Y`-complete
rim vertices must be disjoint from the rim `C`. -/
private theorem minimal_connecting_set_disjoint_rim [Finite V] {G : SimpleGraph V}
    {C : List V} {X Y F : Set V} {π : V → ℕ} {p q fp fq : V}
    (hhole : IsHoleList G C) (heven : Even (cycCount G Y C C.length))
    (hπ2 : ∀ v, π v < 2)
    (hπ : ∀ u v : V, u ∈ C → v ∈ C → u ≠ v → (SameWheelParity G C Y u v ↔ π u = π v))
    (hFsub : F ⊆ (X ∪ Y)ᶜ) (hFconn : ConnectedSet G F) (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (hpC : p ∈ C) (hqC : q ∈ C) (hpnc : ¬ VertexComplete G p Y) (hqnc : ¬ VertexComplete G q Y)
    (hpq : π p ≠ π q) (hfpF : fp ∈ F) (hadjp : G.Adj p fp) (hfqF : fq ∈ F) (hadjq : G.Adj q fq)
    (hFmin : ∀ S : Set V, (S ⊆ (X ∪ Y)ᶜ ∧ ConnectedSet G S ∧
        ∃ p' ∈ C, ∃ q' ∈ C, ¬ VertexComplete G p' Y ∧ ¬ VertexComplete G q' Y ∧ π p' ≠ π q' ∧
          (∃ f ∈ S, G.Adj p' f) ∧ (∃ f ∈ S, G.Adj q' f)) → F.ncard ≤ S.ncard) :
    ∀ f ∈ F, f ∉ C := by
  intro z hzF hzC
  have hznc : ¬ VertexComplete G z Y := hFnc z hzF
  have hzp2 := hπ2 z
  have hpp2 := hπ2 p
  have hqp2 := hπ2 q
  have hshrinkcase : ∀ (r : V) (fr : V), r ∈ C → ¬ VertexComplete G r Y → π z ≠ π r →
      fr ∈ F → G.Adj r fr → False := by
    intro r fr hrC hrnc hzr hfrF hadjr
    have hfrz : fr ≠ z := by
      intro hfz
      have hadjrz : G.Adj r z := by rw [← hfz]; exact hadjr
      have hrzne : r ≠ z := fun h => hzr (by rw [h])
      have hsame : SameWheelParity G C Y r z :=
        sameWheelParity_of_adj_of_not_complete hhole heven hrC hzC hadjrz hrnc
      exact hzr ((hπ r z hrC hzC hrzne).mp hsame).symm
    obtain ⟨D, hDF, -, hfrD, hDconn, ⟨d, hdD, hdadj⟩, hDcard⟩ := shrink hFconn hzF hfrF hfrz
    have := hFmin D ⟨hDF.trans hFsub, hDconn, z, hzC, r, hrC, hznc, hrnc, hzr,
      ⟨d, hdD, hdadj⟩, ⟨fr, hfrD, hadjr⟩⟩
    omega
  rcases (by omega : π z ≠ π p ∨ π z ≠ π q) with h | h
  · exact hshrinkcase p fp hpC hpnc h hfpF hadjp
  · exact hshrinkcase q fq hqC hqnc h hfqF hadjq

/-- Let `G` be in `F₆` with no balanced skew partition, and let `(C, Y)` be an odd wheel such that
no vertex off `C ∪ Y`, not `Y`-complete, has nonadjacent rim neighbours of opposite wheel parity.
Then there are a connected set `F` off `C ∪ Y` with no `Y`-complete vertex, three consecutive
`Y`-complete rim vertices `p₁, p₂, p₃`, and a path from `p₁` to `p₃` with interior in `F` and no
edges from its interior to the rest of the rim. -/
theorem exists_complete_triple_path [Finite V] {G : SimpleGraph V}
    (hG : InF6 G) (hno : ¬ AdmitsBalancedSkewPartition G)
    {C : List V} {Y : Set V} (hodd : IsOddWheel G C Y)
    (hno_opposite : ∀ z : V, z ∉ C → z ∉ Y → ¬ VertexComplete G z Y →
      ∀ x y : V, G.Adj z x → G.Adj z y → ¬ G.Adj x y → ¬ OppositeWheelParity G C Y x y) :
    ∃ (F : Set V) (p₁ p₂ p₃ : V) (P : List V),
      (∀ f ∈ F, f ∉ C) ∧ (∀ f ∈ F, f ∉ Y) ∧ ConnectedSet G F ∧
      (∀ f ∈ F, ¬ VertexComplete G f Y) ∧
      (∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k) ∧
      VertexComplete G p₁ Y ∧ VertexComplete G p₂ Y ∧ VertexComplete G p₃ Y ∧
      IsPathFrom G P p₁ p₃ ∧ (∀ x ∈ interior P, x ∈ F) ∧
      (∀ x ∈ interior P, ∀ u ∈ C, u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → ¬ G.Adj x u) := by
  classical
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have hw : IsWheel G C Y := hodd.1
  have hhole : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_length
  have heven := even_cycCount_of_wheel hBerge hw
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hhole heven
  have hYne : Y.Nonempty := hw.nonempty
  have hYanti : AnticonnectedSet G Y := hw.anticonnected
  have hCY : ∀ v ∈ C, v ∉ Y := hw.notMem
  obtain ⟨a₀, b₀, c₀, d₀, ha₀C, hb₀C, hc₀C, hd₀C, hab₀, hcd₀, -, -, -, -⟩ := hw.exists_edges
  obtain ⟨u₀, w₀, hu₀C, hw₀C, hu₀nc, hw₀nc, hopp₀⟩ :=
    exists_two_nonComplete_opposite hBerge hw hodd
  have hπ₀ : π u₀ ≠ π w₀ := fun h =>
    hopp₀.not_same ((hπ u₀ w₀ hu₀C hw₀C hopp₀.ne).mpr h)
  obtain ⟨X, hXmem⟩ : ∃ X : Set V, ∀ x : V, x ∈ X ↔ VertexComplete G x Y :=
    ⟨{z : V | VertexComplete G z Y}, fun _ => Iff.rfl⟩
  have hXY : Disjoint X Y :=
    Set.disjoint_left.mpr fun z hzX hzY => G.irrefl ((hXmem z).mp hzX z hzY)
  have hXcompl : G.IsCompleteBetween X Y := fun z hz => (hXmem z).mp hz
  have ha₀X : a₀ ∈ X := (hXmem a₀).mpr hab₀.2.1
  have hb₀X : b₀ ∈ X := (hXmem b₀).mpr hab₀.2.2
  have hXne : X.Nonempty := ⟨a₀, ha₀X⟩
  have hXnt : X.Nontrivial := ⟨a₀, ha₀X, b₀, hb₀X, hab₀.1.ne⟩
  have hXYuniv : X ∪ Y ≠ Set.univ := by
    intro h
    have hmem : u₀ ∈ X ∪ Y := by rw [h]; trivial
    rcases hmem with h' | h'
    · exact hu₀nc ((hXmem u₀).mp h')
    · exact hCY u₀ hu₀C h'
  obtain ⟨-, hb2⟩ :=
    connectedSet_outside_complete_pair G hG hno X Y hXne hYne hXY hXcompl
  obtain ⟨hZconn, hZnbr⟩ := hb2 hXYuniv
  have hZnbr' := hZnbr hXnt
  have hu₀Z : u₀ ∈ (X ∪ Y)ᶜ := by
    rintro (h | h)
    · exact hu₀nc ((hXmem u₀).mp h)
    · exact hCY u₀ hu₀C h
  have hw₀Z : w₀ ∈ (X ∪ Y)ᶜ := by
    rintro (h | h)
    · exact hw₀nc ((hXmem w₀).mp h)
    · exact hCY w₀ hw₀C h
  obtain ⟨F, ⟨hFsub, hFconn, hFatt⟩, hFmin⟩ :=
    exists_min_nat
      (fun S : Set V => S ⊆ (X ∪ Y)ᶜ ∧ ConnectedSet G S ∧
        ∃ p ∈ C, ∃ q ∈ C, ¬ VertexComplete G p Y ∧ ¬ VertexComplete G q Y ∧ π p ≠ π q ∧
          (∃ f ∈ S, G.Adj p f) ∧ (∃ f ∈ S, G.Adj q f))
      (fun S => S.ncard)
      ⟨(X ∪ Y)ᶜ, subset_rfl, hZconn, u₀, hu₀C, w₀, hw₀C, hu₀nc, hw₀nc, hπ₀,
        exists_adj_of_connected hZconn hu₀Z hw₀Z hopp₀.ne,
        exists_adj_of_connected hZconn hw₀Z hu₀Z (Ne.symm hopp₀.ne)⟩
  obtain ⟨p, hpC, q, hqC, hpnc, hqnc, hpq, ⟨fp, hfpF, hadjp⟩, ⟨fq, hfqF, hadjq⟩⟩ := hFatt
  have hpqne : p ≠ q := fun h => hpq (by rw [h])
  have hFY : ∀ f ∈ F, f ∉ Y := fun f hf hfY => (hFsub hf) (Set.mem_union_right _ hfY)
  have hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y :=
    fun f hf hfc => (hFsub hf) (Set.mem_union_left _ ((hXmem f).mpr hfc))
  have hpqnadj : ¬ G.Adj p q := by
    intro hadj
    have := (hπ p q hpC hqC hpqne).mp
      (sameWheelParity_of_adj_of_not_complete hhole heven hpC hqC hadj hpnc)
    exact hpq this
  have hFC : ∀ f ∈ F, f ∉ C := minimal_connecting_set_disjoint_rim hhole heven hπ2 hπ hFsub
    hFconn hFnc hpC hqC hpnc hqnc hpq hfpF hadjp hfqF hadjq hFmin
  have hpatt : p ∈ attachments G F {u : V | u ∈ C} := ⟨hpC, fp, hfpF, hadjp⟩
  have hqatt : q ∈ attachments G F {u : V | u ∈ C} := ⟨hqC, fq, hfqF, hadjq⟩
  have houtcome := wheel_or_triple_of_opposite_attachments G hG C Y hw F hFC hFY
      hFconn hFnc
    (attachments G F {u : V | u ∈ C}) rfl
    ⟨p, hpatt, q, hqatt, hpqne, hpC, hqC, fun hs => hpq ((hπ p q hpC hqC hpqne).mp hs)⟩
    ⟨p, hpatt, q, hqatt, hpqne, hpqnadj⟩
  rcases houtcome with ⟨v', hv'F, hWwheel⟩ | ⟨v', hv'F, hdeg, p₁, p₂, p₃, hpath, hblock,
      hW1, hW2, hW3, hother⟩ | ⟨p₁, p₂, p₃, hblock, hY1, hY2, hY3, P, hPfrom, hPF, hPno⟩
  · exact absurd hWwheel (not_isWheel_union hBerge hw hno_opposite
      (hFC v' hv'F) (hFY v' hv'F) (hFnc v' hv'F))
  · exact absurd trivial (fun _ => false_of_complete_triple_neighbour hBerge hw hno_opposite
      (hFC v' hv'F) (hFY v' hv'F) (hFnc v' hv'F) hdeg hpath hblock hW1 hW2 hW3 hother)
  · exact ⟨F, p₁, p₂, p₃, P, hFC, hFY, hFconn, hFnc, hblock, hY1, hY2, hY3, hPfrom, hPF, hPno⟩

end PaperLib.PerfectGraph
