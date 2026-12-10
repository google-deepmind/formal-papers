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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.CommonNonneighbours
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The saturating case and the first leap

Let a knot have paths of length one, and let `X = nonAttachments G K F` be the set of vertices of
the knot with no neighbour in `F`. Suppose `X` saturates the line graph carried by the knot in the
complement. This file shows that `X` contains both paths of the knot and misses both antipaths. Then
`a₁-y₁-Q₁-x₁-b₁` is an odd antipath in `G`, its ends have no neighbour in `F`, and each internal
vertex has one. If `Q₁` has length at least three, the Roussel–Rubio lemma in the complement gives a
leap for it in `F`.

## Main results

* `nonAttachments_of_saturates`: the set contains the paths and misses the antipaths
* `exists_leap_of_long_antipath`: a leap exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `Q` be an antipath from `x` to `y`, and let `a, b` be adjacent vertices off `Q`. Suppose the
only nonneighbour of `a` on `Q` is `y`, and the only nonneighbour of `b` on `Q` is `x`. Then `b-Q-a`
is a path in the complement of `G`. -/
theorem isPathFrom_compl_of_antipath_ends {G : SimpleGraph V} {Q : List V} {a b x y : V}
    (hQ : IsAntipathFrom G Q x y) (hab : G.Adj a b)
    (haQ : a ∉ Q) (hbQ : b ∉ Q)
    (hN : ∀ u ∈ Q, ∀ w ∈ ({a, b} : Set V),
      (¬ G.Adj u w ↔ ((w = a ∧ u = y) ∨ (w = b ∧ u = x)))) :
    IsPathFrom Gᶜ (b :: (Q ++ [a])) b a := by
  have hx := (isPathFrom_ends_mem hQ).1
  have hy := (isPathFrom_ends_mem hQ).2
  have hb : ∀ u ∈ Q, Gᶜ.Adj b u ↔ u = x := by
    intro u hu
    have hne : b ≠ u := fun h => hbQ (h ▸ hu)
    rw [G.compl_adj, and_iff_right hne, G.adj_comm, hN u hu b (by simp)]
    simp [hab.ne.symm]
  have ha : ∀ u ∈ Q, Gᶜ.Adj a u ↔ u = y := by
    intro u hu
    have hne : a ≠ u := fun h => haQ (h ▸ hu)
    rw [G.compl_adj, and_iff_right hne, G.adj_comm, hN u hu a (by simp)]
    simp [hab.ne]
  exact isPathFrom_cons_concat hQ ((hb x hx).mpr rfl) ((ha y hy).mpr rfl)
    (fun h => h.2 hab.symm) hab.ne.symm hbQ haQ
    (fun u hu hne h => hne ((hb u hu).mp h))
    (fun u hu hne h => hne ((ha u hu).mp h))

/-- Missing one vertex of a saturating triangle puts each of the other vertices in `X`. -/
private theorem mem_of_missed_triangle {X T : Set V} (h : (T \ X).Subsingleton)
    {x v : V} (hx : x ∈ T) (hxX : x ∉ X) (hv : v ∈ T) (hne : v ≠ x) : v ∈ X := by
  by_contra hvX
  exact hne (h ⟨hv, hvX⟩ ⟨hx, hxX⟩)

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- An extended odd antipath `b :: (Q ++ [a])` with ends in `nonAttachments G K F` and interior
disjoint from it has odd length, avoids `F`, and has no edge complete to `F` in `Gᶜ`. -/
private theorem extended_antipath_setup [Finite V] {G : SimpleGraph V}
    {K F : Set V} (hF : F ⊆ Kᶜ) (hconn : ConnectedSet G F)
    {Q : List V} {a b : V} (hp : IsPathFrom Gᶜ (b :: (Q ++ [a])) b a)
    (hodd : Odd (pathLength Q)) (hQK : ∀ w ∈ Q, w ∈ K)
    (ha : a ∈ nonAttachments G K F) (hb : b ∈ nonAttachments G K F)
    (hmiss : Disjoint (nonAttachments G K F) {v | v ∈ Q}) :
    AnticonnectedSet Gᶜ F ∧ pathLength (b :: (Q ++ [a])) = pathLength Q + 2 ∧
      Odd (pathLength (b :: (Q ++ [a]))) ∧ (∀ w ∈ b :: (Q ++ [a]), w ∉ F) ∧
      ¬ ∃ u ∈ b :: (Q ++ [a]), ∃ v ∈ b :: (Q ++ [a]), EdgeComplete Gᶜ F u v := by
  classical
  have := Fintype.ofFinite V
  have hanti : AnticonnectedSet Gᶜ F := by
    unfold AnticonnectedSet
    rwa [compl_compl]
  have hlen : pathLength (b :: (Q ++ [a])) = pathLength Q + 2 := by
    have hQne : Q ≠ [] := fun h => by simp [h, pathLength] at hodd
    have hpos : 0 < Q.length := List.length_pos_iff.mpr hQne
    rw [pathLength_cons_append_singleton]
    unfold pathLength
    omega
  have hpodd : Odd (pathLength (b :: (Q ++ [a]))) := hlen ▸ hodd.add_even (by decide)
  have hpF : ∀ w ∈ b :: (Q ++ [a]), w ∉ F := by
    intro w hw hwF
    have hwK : w ∈ K := by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | hw | rfl
      · exact hb.1
      · exact hQK w hw
      · exact ha.1
    exact hF hwF hwK
  have hnoedge : ¬ ∃ u ∈ b :: (Q ++ [a]), ∃ v ∈ b :: (Q ++ [a]), EdgeComplete Gᶜ F u v := by
    apply no_complete_edge hp (by omega)
    intro w hw hcomplete
    have hwQ : w ∈ Q := by simpa [interior] using hw
    exact Set.disjoint_left.mp hmiss ⟨hQK w hwQ, hcomplete⟩ hwQ
  exact ⟨hanti, hlen, hpodd, hpF, hnoedge⟩

omit [DecidableEq V] [Fintype V] in
/-- If `nonAttachments G K F` contains both path ends `a, b` and misses one odd antipath `Q`, then
it also misses any complete companion antipath `Q'`. -/
private theorem other_antipath_missed [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {K F : Set V} (hF : F ⊆ Kᶜ) (hconn : ConnectedSet G F)
    {Q Q' : List V} {a b : V}
    (hp : IsPathFrom Gᶜ (b :: (Q ++ [a])) b a)
    (hodd : Odd (pathLength Q))
    (hQK : ∀ w ∈ Q, w ∈ K)
    (ha : a ∈ nonAttachments G K F) (hb : b ∈ nonAttachments G K F)
    (hmiss : Disjoint (nonAttachments G K F) {v | v ∈ Q})
    (hcomp : G.IsCompleteBetween {v | v ∈ Q} {v | v ∈ Q'}) :
    Disjoint (nonAttachments G K F) {v | v ∈ Q'} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hanti, -, hpodd, hpF, hnoedge⟩ :=
    extended_antipath_setup hF hconn hp hodd hQK ha hb hmiss
  apply Set.disjoint_left.mpr
  intro v hv hvQ'
  obtain ⟨w, hw, hadj⟩ := exists_interior_adj_of_vertexComplete Gᶜ
    hG.compl F hanti (b :: (Q ++ [a])) b a hp hpF hpodd
    hb.2 ha.2 hnoedge v hv.2
  have hwQ : w ∈ Q := by simpa [interior] using hw
  exact hadj.2 (hcomp hwQ hvQ').symm

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let a knot have paths of length one, with vertex set `K`, and let `F` be a
connected set outside `K` with attachments that are not local for the knot. Let `L(H)` be the
appearance of `K₄` in the complement carried by `K`, matched to the knot by
`KnotAppearanceDictionary`. If `nonAttachments G K F` saturates `L(H)`, then it contains `P₁` and
`P₂` and is disjoint from `Q₁` and `Q₂`. -/
theorem nonAttachments_of_saturates [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (hsat : SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F}) :
    ({v | v ∈ P₁} ∪ {v | v ∈ P₂} : Set V) ⊆ nonAttachments G K F ∧
    Disjoint (nonAttachments G K F) {v | v ∈ Q₁} ∧
    Disjoint (nonAttachments G K F) {v | v ∈ Q₂} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨d12, d1q1, d1q2, d2q1, d2q2, dq, l1, l2, lq1, lq2, hanti, hcomp,
    e11, e12, e21, e22, n11, n12, n21, n22⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨hN, _, _, _, _, _, hbvs, _, _, _, _, hN1, hN2, hN3, hN4, _, _⟩ := hdict
  have ha1 := (isPathFrom_ends_mem hP₁).1
  have hb1 := (isPathFrom_ends_mem hP₁).2
  have ha2 := (isPathFrom_ends_mem hP₂).1
  have hb2 := (isPathFrom_ends_mem hP₂).2
  have hx1 := (isPathFrom_ends_mem hQ₁).1
  have hy1 := (isPathFrom_ends_mem hQ₁).2
  have hx2 := (isPathFrom_ends_mem hQ₂).1
  have hy2 := (isPathFrom_ends_mem hQ₂).2
  have ht1 := subsingleton_clique_diff_nonAttachments phi N hN hsat (c := c₁) (by rw [hbvs]; simp)
  have ht2 := subsingleton_clique_diff_nonAttachments phi N hN hsat (c := c₂) (by rw [hbvs]; simp)
  have ht3 := subsingleton_clique_diff_nonAttachments phi N hN hsat (c := c₃) (by rw [hbvs]; simp)
  have ht4 := subsingleton_clique_diff_nonAttachments phi N hN hsat (c := c₄) (by rw [hbvs]; simp)
  rw [hN1] at ht1
  rw [hN2] at ht2
  rw [hN3] at ht3
  rw [hN4] at ht4
  have hQ1K : ∀ w ∈ Q₁, w ∈ K := by rw [hK]; exact fun _ hw => Or.inl (Or.inr hw)
  have hQ2K : ∀ w ∈ Q₂, w ∈ K := by rw [hK]; exact fun _ hw => Or.inr hw
  have hpair1 := eq_pair_of_length_one hP₁ hP₁len
  have hpair2 := eq_pair_of_length_one hP₂ hP₂len
  have hab := isPathFrom_ends_adj_of_length_one hP₁ hP₁len
  have hp1 := isPathFrom_compl_of_antipath_ends hQ₁ hab (d1q1 _ ha1) (d1q1 _ hb1) n11
  have hp2 := isPathFrom_compl_of_antipath_ends hQ₂ hab (d1q2 _ ha1) (d1q2 _ hb1) n12
  obtain ⟨⟨_, _, odd1, odd2⟩, _⟩ := odd_and_short_of_isKnot G hG _ _ _ _
      hknot
  have hends : Disjoint (nonAttachments G K F) {v | v ∈ Q₁} ∨
      Disjoint (nonAttachments G K F) {v | v ∈ Q₂} :=
    disjoint_nonAttachments_antipath hknot hK hFsub hP₁len hP₂len hFattach phi happ hsat
  have hfour : a₁ ∈ nonAttachments G K F ∧ b₁ ∈ nonAttachments G K F ∧
      a₂ ∈ nonAttachments G K F ∧ b₂ ∈ nonAttachments G K F := by
    rcases hends with hm | hm
    · have hxX : x₁ ∉ nonAttachments G K F := fun h => Set.disjoint_left.mp hm h hx1
      have hyX : y₁ ∉ nonAttachments G K F := fun h => Set.disjoint_left.mp hm h hy1
      exact ⟨mem_of_missed_triangle ht3 (by simp) hyX (by simp) (fun h => d1q1 _ ha1 (h ▸ hy1)),
        mem_of_missed_triangle ht1 (by simp) hxX (by simp) (fun h => d1q1 _ hb1 (h ▸ hx1)),
        mem_of_missed_triangle ht3 (by simp) hyX (by simp) (fun h => d2q1 _ ha2 (h ▸ hy1)),
        mem_of_missed_triangle ht1 (by simp) hxX (by simp) (fun h => d2q1 _ hb2 (h ▸ hx1))⟩
    · have hxX : x₂ ∉ nonAttachments G K F := fun h => Set.disjoint_left.mp hm h hx2
      have hyX : y₂ ∉ nonAttachments G K F := fun h => Set.disjoint_left.mp hm h hy2
      exact ⟨mem_of_missed_triangle ht4 (by simp) hyX (by simp) (fun h => d1q2 _ ha1 (h ▸ hy2)),
        mem_of_missed_triangle ht2 (by simp) hxX (by simp) (fun h => d1q2 _ hb1 (h ▸ hx2)),
        mem_of_missed_triangle ht2 (by simp) hxX (by simp) (fun h => d2q2 _ ha2 (h ▸ hx2)),
        mem_of_missed_triangle ht4 (by simp) hyX (by simp) (fun h => d2q2 _ hb2 (h ▸ hy2))⟩
  obtain ⟨ha1X, hb1X, ha2X, hb2X⟩ := hfour
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [hpair1, hpair2, Set.mem_union, Set.mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | (rfl | rfl)
    exacts [ha1X, hb1X, ha2X, hb2X]
  · rcases hends with hm | hm
    · exact ⟨hm, other_antipath_missed hG hFsub hFconn hp1 odd1 hQ1K ha1X hb1X hm hcomp⟩
    · exact ⟨other_antipath_missed hG hFsub hFconn hp2 odd2 hQ2K ha1X hb1X hm
        (fun u hu v hv => (hcomp hv hu).symm), hm⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let `F` be a connected set outside `K`, and let `b-Q-a` be a path in the
complement, where `Q` lies in `K` and has odd length at least three. If `a` and `b` lie in
`nonAttachments G K F` and `Q` does not meet it, then `F` contains a leap for `b-Q-a` in the
complement. -/
theorem exists_leap_of_long_antipath [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {K F : Set V} (hF : F ⊆ Kᶜ) (hconn : ConnectedSet G F)
    {Q : List V} {a b : V} (hp : IsPathFrom Gᶜ (b :: (Q ++ [a])) b a)
    (hodd : Odd (pathLength Q)) (hlong : 3 ≤ pathLength Q)
    (hQK : ∀ w ∈ Q, w ∈ K) (ha : a ∈ nonAttachments G K F) (hb : b ∈ nonAttachments G K F)
    (hmiss : Disjoint (nonAttachments G K F) {v | v ∈ Q}) :
    ∃ f₁ ∈ F, ∃ f₂ ∈ F, IsLeapForPath Gᶜ (b :: (Q ++ [a])) f₁ f₂ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hanti, hlen, hpodd, hpF, hnoedge⟩ :=
    extended_antipath_setup hF hconn hp hodd hQK ha hb hmiss
  rcases completeEdge_or_leap_or_short_antipath Gᶜ hG.compl
    F hanti (b :: (Q ++ [a])) b a hp hpF hpodd hb.2 ha.2 with he | hl | ⟨h3, _⟩
  · exact (hnoedge he).elim
  · exact hl.2
  · omega

end PaperLib.PerfectGraph
