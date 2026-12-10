/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.AttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.NonadjacentAttachmentCopies
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.LargerStriation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.OneEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.StripNeighbourCopies
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.StripReplacement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A smallest connected set with nonlocal attachments

Let `G` and the maximal striation `(S, T)` satisfy `MaximalStriationHypotheses`. The connected set
theorem for striations says that a connected set `F` off the striation, whose vertices all have
local neighbourhoods, has local attachments. Its proof takes a counterexample with `F` as small as
possible. This file sets up that choice and proves its main steps. If an attachment on a strip and
one on an antistrip are nonadjacent, then `F` is the interior of a path between them. The
attachments meet at most one strip. Otherwise a knot built from a twist would give, by the
attachment theorem for knots, a vertex of `F` with neighbours on two strips. No antirung lies inside
the attachments. Finally, the second outcome of the attachment theorem, for a knot built from a
twist, leads to a larger striation. The file also shows that rungs and antirungs of a twist form a
knot, and proves small facts about strips.

## Main definitions

* `MaximalStriationHypotheses`: the hypotheses on `G` and the striation
* `ConnectedLocalSet`: a connected set whose vertices have local neighbourhoods
* `SmallerSubsetsLocal`: smaller such subsets have local attachments
* `KnotOneEndCopyOutcome`: the second outcome of the attachment theorem for knots

## Main results

* `minimal_path_between_attachments`: `F` is the interior of a path
* `eq_of_attachments_meet_strips`: at most one strip is met
* `exists_not_attachment_of_antirung`: no antirung lies inside the attachments
* `false_of_knotOneEndCopyOutcome`: the second outcome is impossible

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The hypothesis packages -/

/-- The hypotheses on `G` and a striation `(S, T)`. The graph `G` is Berge, no `K₄`-enlargement
appears in `G` or its complement, neither `G` nor its complement has an overshadowed appearance of
`K₄`, and `(S, T)` is a maximal striation. -/
@[expose] def MaximalStriationHypotheses (Gx : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V) : Prop :=
  IsBerge Gx ∧
  (¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
    IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J')) ∧
  (¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V) (φ : H.lineGraph ≃g Gx.induce K'),
    IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ) ∧
  (¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V) (φ : H.lineGraph ≃g Gxᶜ.induce K'),
    IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ) ∧
  MaximalStriation Gx S T

/-- The set `F` lies off the striation and is connected, and for each `f ∈ F` the set of neighbours
of `f` in the striation is local. -/
@[expose] def ConnectedLocalSet (Gx : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (F : Set V) : Prop :=
  F ⊆ (striationVertices S T)ᶜ ∧ ConnectedSet Gx F ∧
  ∀ f ∈ F, LocalForStriation Gx S T (Gx.neighborSet f ∩ striationVertices S T)

/-- Every subset of `F` with fewer vertices that satisfies `ConnectedLocalSet` has local attachments
to the striation. -/
@[expose] def SmallerSubsetsLocal (Gx : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (F : Set V) : Prop :=
  ∀ F' : Set V, F' ⊆ F → F'.ncard < F.ncard → ConnectedLocalSet Gx S T F' →
    LocalForStriation Gx S T (attachments Gx F' (striationVertices S T))

omit [Fintype V] [DecidableEq V] in
/-- Let `(S, T)` be a striation, and let `F` satisfy `ConnectedLocalSet` and `SmallerSubsetsLocal`.
If `u` is an attachment of `F` on a strip and `w` is a nonadjacent attachment of `F` on an
antistrip, then `F` is the interior of an induced path from `u` to `w` with at least three vertices.
-/
theorem minimal_path_between_attachments [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hL : IsStriation Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin : SmallerSubsetsLocal Gx S T
        F) {u w : V}
    (hu : u ∈ attachments Gx F (striationVertices S T))
    (hw : w ∈ attachments Gx F (striationVertices S T))
    (huS : u ∈ ⋃ i : Fin m, stripVertices (S i))
    (hwT : w ∈ ⋃ j : Fin n, stripVertices (T j)) (huw : ¬ Gx.Adj u w) :
    ∃ p : List V, IsPathFrom Gx p u w ∧ 3 ≤ p.length ∧
      {z : V | z ∈ interior p} = F := by
  have := Fintype.ofFinite V
  obtain ⟨huL, fu, hfuF, hufu⟩ := hu
  obtain ⟨hwL, fw, hfwF, hwfw⟩ := hw
  have huF : u ∉ F := fun h => hF.1 h huL
  have hwF : w ∉ F := fun h => hF.1 h hwL
  have huwne : u ≠ w := by
    obtain ⟨i, hui⟩ := Set.mem_iUnion.mp huS
    obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp hwT
    obtain ⟨-, -, -, -, hdisjST, -⟩ := hL
    exact fun huw => Set.disjoint_left.mp (hdisjST i j) hui (huw ▸ hwj)
  obtain ⟨p, hp, hp3, hpF, hpconn, hpua, hpwa⟩ :=
    exists_path_interior_attached hF.2.1 huwne huw
      ⟨fu, hfuF, hufu⟩ ⟨fw, hfwF, hwfw⟩
  let F' : Set V := {z : V | z ∈ interior p}
  have hsub : F' ⊆ F := hpF
  have hcand : ConnectedLocalSet Gx S T F' :=
    ⟨fun z hz => hF.1 (hpF z hz), hpconn,
      fun z hz => hF.2.2 z (hpF z hz)⟩
  obtain ⟨du, hduI, hudu⟩ := hpua
  obtain ⟨dw, hdwI, hwdw⟩ := hpwa
  have hu' : u ∈ attachments Gx F' (striationVertices S T) :=
    ⟨huL, du, hduI, hudu⟩
  have hw' : w ∈ attachments Gx F' (striationVertices S T) :=
    ⟨hwL, dw, hdwI, hwdw⟩
  have hnlocal : ¬ LocalForStriation Gx S T
      (attachments Gx F' (striationVertices S T)) := by
    rintro ⟨-, -, hcomplete⟩
    exact huw (hcomplete ⟨hu', huS⟩ ⟨hw', hwT⟩)
  have hnlt : ¬ F'.ncard < F.ncard := fun hlt => hnlocal (hmin F' hsub hlt hcand)
  have heq : F' = F :=
    Set.eq_of_subset_of_ncard_le hsub (not_lt.mp hnlt) (Set.toFinite F)
  exact ⟨p, hp, hp3, heq⟩

/-! ### Attachments meet at most one strip -/

omit [Fintype V] [DecidableEq V] in
/-- Every vertex of a strip lies on a rung of it. -/
theorem exists_sRung_mem_of_isStrip {G : SimpleGraph V} {Sx : Set V × Set V × Set V}
    (h : IsStrip G Sx) {v : V} (hv : v ∈ stripVertices Sx) :
    ∃ p : List V, IsSRung G Sx p ∧ v ∈ p := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨-, -, -, -, -, hcov⟩ := h
  exact hcov v hv

omit [Fintype V] [DecidableEq V] in
/-- Every strip has a rung. -/
theorem exists_sRung_of_isStrip {G : SimpleGraph V} {Sx : Set V × Set V × Set V}
    (h : IsStrip G Sx) : ∃ p : List V, IsSRung G Sx p := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨-, -, -, ⟨a, ha⟩, -, hcov⟩ := h
  obtain ⟨p, hp, -⟩ := hcov a (Set.mem_union_left _ (Set.mem_union_left _ ha))
  exact ⟨p, hp⟩

omit [Fintype V] [DecidableEq V] in
/-- In a striation, every strip `Sᵢ` and every antistrip `Tⱼ` lie in a twist `(Sᵢ, Sᵢ', Tⱼ, Tⱼ')`
with some other strip `Sᵢ'` and some other antistrip `Tⱼ'`. -/
theorem exists_twist_through {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) (i : Fin m) (j : Fin n) :
    ∃ i' : Fin m, ∃ j' : Fin n, i ≠ i' ∧ j ≠ j' ∧
      IsTwist G (S i) (S i') (T j) (T j') := by
  obtain ⟨-, -, -, -, -, -, -, hm, -, -, -, hparall, htwS, -⟩ := hL
  obtain ⟨i', hii'⟩ : ∃ i' : Fin m, i ≠ i' := by
    by_cases hi : (i : ℕ) = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have : (i : ℕ) = 1 := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      exact hi (congrArg Fin.val h)
  have hpar : ∀ k : Fin n,
      ParallelStripAntistrip G (S i) (T k) ∨ CoParallel G (S i) (T k) := hparall i
  have hpar' : ∀ k : Fin n,
      ParallelStripAntistrip G (S i') (T k) ∨ CoParallel G (S i') (T k) := hparall i'
  let Ag : Fin n → Prop := fun k => AgreeOn G (S i) (S i') (T k)
  let Ds : Fin n → Prop := fun k =>
    (ParallelStripAntistrip G (S i) (T k) ∧ CoParallel G (S i') (T k)) ∨
      (CoParallel G (S i) (T k) ∧ ParallelStripAntistrip G (S i') (T k))
  have hcover : ∀ k, Ag k ∨ Ds k := by
    intro k
    rcases hpar k with h | h <;> rcases hpar' k with h' | h' <;>
      simp only [Ag, Ds, AgreeOn] <;> tauto
  obtain ⟨c, d, hcd, htw'⟩ : ∃ c d : Fin n, c ≠ d ∧
      IsTwist G (S i) (S i') (T c) (T d) := by
    rcases lt_trichotomy i i' with hil | heq | hil
    · exact htwS i i' hil
    · exact absurd heq hii'
    · obtain ⟨c, d, hcd, htw⟩ := htwS i' i hil
      refine ⟨c, d, hcd, ?_⟩
      simp only [IsTwist, AgreeOn] at htw ⊢
      tauto
  have htwCD : (Ag c ∧ Ds d) ∨ (Ag d ∧ Ds c) := by
    simpa only [IsTwist, Ag, Ds] using htw'
  have choose_partner : ∀ c d : Fin n, c ≠ d → Ag c → Ds d →
      ∃ j' : Fin n, j ≠ j' ∧ ((Ag j ∧ Ds j') ∨ (Ag j' ∧ Ds j)) := by
    intro c d hcd hc hd
    by_cases hjd : j = d
    · refine ⟨c, ?_, Or.inr ⟨hc, by simpa [hjd] using hd⟩⟩
      exact fun hjc => hcd (hjc.symm.trans hjd)
    · rcases hcover j with hj | hj
      · exact ⟨d, hjd, Or.inl ⟨hj, hd⟩⟩
      · by_cases hjc : j = c
        · exact ⟨d, hjd, Or.inl ⟨by simpa [hjc] using hc, hd⟩⟩
        · exact ⟨c, hjc, Or.inr ⟨hc, hj⟩⟩
  have hjex : ∃ j' : Fin n, j ≠ j' ∧ ((Ag j ∧ Ds j') ∨ (Ag j' ∧ Ds j)) := by
    rcases htwCD with ⟨hc, hd⟩ | ⟨hd, hc⟩
    · exact choose_partner c d hcd hc hd
    · exact choose_partner d c hcd.symm hd hc
  obtain ⟨j', hjj', htwj⟩ := hjex
  refine ⟨i', j', hii', hjj', ?_⟩
  simpa only [IsTwist, Ag, Ds] using htwj

omit [Fintype V] [DecidableEq V] in
/-- Reversal does not change the vertex set of a list. -/
theorem mem_iff_of_eq_or_reverse {p q : List V} (h : q = p ∨ q = p.reverse) (v : V) :
    v ∈ q ↔ v ∈ p := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact List.mem_reverse

omit [Fintype V] [DecidableEq V] in
/-- From a knot edge clause between `P` and `{c, c'}`, the only vertex of `P` adjacent to `c` is
the end `a`. -/
private theorem edge_end {G : SimpleGraph V} {P : List V} {a a' c c' : V} (hcc : c ≠ c')
    (E : ∀ u ∈ P, ∀ w ∈ ({c, c'} : Set V),
      (G.Adj u w ↔ ((u = a ∧ w = c) ∨ (u = a' ∧ w = c')))) :
    ∀ u ∈ P, u ≠ a → ¬ G.Adj u c := by
  intro u hu hua hadj
  rcases (E u hu c (Set.mem_insert _ _)).mp hadj with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact hua h1
  · exact hcc h2

omit [DecidableEq V] [Fintype V] in
/-- The third bullet of `IsKnot` with the two ends of the antipath exchanged. -/
private theorem swap_E {G : SimpleGraph V} {P : List V} {a a' c c' : V}
    (E : ∀ u ∈ P, ∀ w ∈ ({c, c'} : Set V),
      (G.Adj u w ↔ ((u = a ∧ w = c) ∨ (u = a' ∧ w = c')))) :
    ∀ u ∈ P, ∀ w ∈ ({c', c} : Set V),
      (G.Adj u w ↔ ((u = a' ∧ w = c') ∨ (u = a ∧ w = c))) := by
  classical
  intro u hu w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  have h := E u hu w (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  tauto

omit [DecidableEq V] [Fintype V] in
/-- Suppose the only vertex of `Q` not adjacent to `a` is `x'`, and the only vertex of `Q` not
adjacent to `a'` is `x`. The same statement holds with `a, a'` exchanged and `x, x'` exchanged. -/
theorem knotNonadj_swap {G : SimpleGraph V} {Q : List V} {a a' x x' : V}
    (N : ∀ u ∈ Q, ∀ w ∈ ({a, a'} : Set V),
      (¬ G.Adj u w ↔ ((w = a ∧ u = x') ∨ (w = a' ∧ u = x)))) :
    ∀ u ∈ Q, ∀ w ∈ ({a', a} : Set V),
      (¬ G.Adj u w ↔ ((w = a' ∧ u = x) ∨ (w = a ∧ u = x'))) := by
  classical
  intro u hu w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  have h := N u hu w (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  tauto

omit [Fintype V] [DecidableEq V] in
/-- Suppose the only vertex of `Q` not adjacent to `a` is `x'`, and the only vertex of `Q` not
adjacent to `a'` is `x`. If `a ≠ a'`, `x ≠ x'` and `x ∈ Q`, then `x` is adjacent to `a`. -/
theorem adj_of_knotNonadj {G : SimpleGraph V} {Q : List V} {a a' x x' : V}
    (haa : a ≠ a') (hxx : x ≠ x') (hxQ : x ∈ Q)
    (N : ∀ u ∈ Q, ∀ w ∈ ({a, a'} : Set V),
      (¬ G.Adj u w ↔ ((w = a ∧ u = x') ∨ (w = a' ∧ u = x)))) :
    G.Adj x a := by
  by_contra h
  rcases (N x hxQ a (Set.mem_insert _ _)).mp h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact hxx h2
  · exact haa h1

omit [Fintype V] [DecidableEq V] in
/-- Suppose the only vertex of `Q` not adjacent to `a` is `x'`, and the only vertex of `Q` not
adjacent to `a'` is `x`. If `a ≠ a'` and `x ≠ x'`, then every vertex of `Q` is adjacent to `a` or to
`a'`. -/
theorem adj_or_adj_of_knotNonadj {G : SimpleGraph V} {Q : List V} {a a' x x' : V}
    (haa : a ≠ a') (hxx : x ≠ x')
    (N : ∀ u ∈ Q, ∀ w ∈ ({a, a'} : Set V),
      (¬ G.Adj u w ↔ ((w = a ∧ u = x') ∨ (w = a' ∧ u = x)))) :
    ∀ u ∈ Q, G.Adj u a ∨ G.Adj u a' := by
  intro u hu
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  rcases (N u hu a (Set.mem_insert _ _)).mp h1 with ⟨-, e1⟩ | ⟨e1, -⟩
  · rcases (N u hu a' (Set.mem_insert_of_mem _ rfl)).mp h2 with ⟨e2, -⟩ | ⟨-, e2⟩
    · exact haa e2.symm
    · exact hxx (e2.symm.trans e1)
  · exact haa e1

omit [Fintype V] [DecidableEq V] in
/-- Minimality identifies any connected subset whose attachments are already non-local. -/
private theorem minimal_eq_of_nonlocal_subset [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {F F' : Set V} (hF : ConnectedLocalSet Gx S T F) (hmin : SmallerSubsetsLocal Gx S T F)
    (hsub : F' ⊆ F) (hconn : ConnectedSet Gx F')
    (hnot : ¬ LocalForStriation Gx S T (attachments Gx F' (striationVertices S T))) :
    F' = F := by
  have := Fintype.ofFinite V
  apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite F)
  by_contra hcard
  exact hnot (hmin F' hsub (by omega)
    ⟨fun v hv => hF.1 (hsub hv), hconn, fun v hv => hF.2.2 v (hsub hv)⟩)

omit [DecidableEq V] [Fintype V] in
/-- If no vertex of `F` sees both `P₁` and `P₂`, then no vertex of `F` can copy an antipath end of
the knot on `P₁ ∪ P₂`. -/
private lemma false_of_knot_copy_antipath_end {Gx : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ x y : V} {Q' : List V} {F : Set V} {f : V}
    (hp₁ : IsPathFrom Gx P₁ a₁ b₁) (hp₂ : IsPathFrom Gx P₂ a₂ b₂)
    (hq₁ : IsPathFrom Gxᶜ Q₁ x₁ y₁) (hq₂ : IsPathFrom Gxᶜ Q₂ x₂ y₂)
    (l1 : 1 ≤ pathLength P₁) (l2 : 1 ≤ pathLength P₂)
    (l3 : 1 ≤ pathLength Q₁) (l4 : 1 ≤ pathLength Q₂)
    (N11 : ∀ u ∈ Q₁, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₁ ∧ u = y₁) ∨ (w = b₁ ∧ u = x₁))))
    (N12 : ∀ u ∈ Q₂, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₁ ∧ u = y₂) ∨ (w = b₁ ∧ u = x₂))))
    (N21 : ∀ u ∈ Q₁, ∀ w ∈ ({a₂, b₂} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₂ ∧ u = y₁) ∨ (w = b₂ ∧ u = x₁))))
    (N22 : ∀ u ∈ Q₂, ∀ w ∈ ({a₂, b₂} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₂ ∧ u = x₂) ∨ (w = b₂ ∧ u = y₂))))
    (hkey : ∀ f ∈ F, ∀ u ∈ P₁, ∀ w ∈ P₂, Gx.Adj f u → Gx.Adj f w → False)
    (hfF : f ∈ F)
    (hcase : (x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
      (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁))
    (hcopy : ∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
      (Gx.Adj f w ↔ Gx.Adj x w)) : False := by
  obtain ⟨ha₁P, hb₁P⟩ := isPathFrom_ends_mem hp₁
  obtain ⟨ha₂P, hb₂P⟩ := isPathFrom_ends_mem hp₂
  obtain ⟨hx₁Q, hy₁Q⟩ := isPathFrom_ends_mem hq₁
  obtain ⟨hx₂Q, hy₂Q⟩ := isPathFrom_ends_mem hq₂
  have hab₁ := isPathFrom_ends_ne hp₁ l1
  have hab₂ := isPathFrom_ends_ne hp₂ l2
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  have hxy₂ := isPathFrom_ends_ne hq₂ l4
  have step : ∀ α ∈ P₁, ∀ β ∈ P₂, Gx.Adj x α → Gx.Adj x β → False := fun α hα β hβ hxα hxβ =>
    hkey f hfF α hα β hβ
      ((hcopy α (Or.inl (Or.inl hα))).mpr hxα) ((hcopy β (Or.inl (Or.inr hβ))).mpr hxβ)
  rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h
  · exact step a₁ ha₁P a₂ ha₂P (h.1 ▸ adj_of_knotNonadj hab₁ hxy₁ hx₁Q N11)
      (h.1 ▸ adj_of_knotNonadj hab₂ hxy₁ hx₁Q N21)
  · exact step b₁ hb₁P b₂ hb₂P
      (h.1 ▸ adj_of_knotNonadj hab₁.symm hxy₁.symm hy₁Q (knotNonadj_swap N11))
      (h.1 ▸ adj_of_knotNonadj hab₂.symm hxy₁.symm hy₁Q (knotNonadj_swap N21))
  · exact step a₁ ha₁P b₂ hb₂P (h.1 ▸ adj_of_knotNonadj hab₁ hxy₂ hx₂Q N12)
      (h.1 ▸ adj_of_knotNonadj hab₂.symm hxy₂ hx₂Q (knotNonadj_swap N22))
  · exact step b₁ hb₁P a₂ ha₂P
      (h.1 ▸ adj_of_knotNonadj hab₁.symm hxy₂.symm hy₂Q (knotNonadj_swap N12))
      (h.1 ▸ adj_of_knotNonadj hab₂ hxy₂.symm hy₂Q N22)

omit [DecidableEq V] [Fintype V] in
/-- Outcome 2 of the knot attachment theorem cannot occur when `F` has attachments on both `P₁'`
and `P₂'`. -/
private lemma false_of_two_strips_out2 [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hF : ConnectedLocalSet Gx S T F) (hmin : SmallerSubsetsLocal Gx S T F)
    {P₁' P₂' Q₁' Q₂' Pp Pp' R : List V} {v₁ v₂ a c r₁ r₂ : V}
    (hv₁X : v₁ ∈ attachments Gx F (striationVertices S T)) (hv₁P : v₁ ∈ P₁')
    (hv₂X : v₂ ∈ attachments Gx F (striationVertices S T)) (hv₂P : v₂ ∈ P₂')
    (hSmemP₁ : ∀ v ∈ P₁', v ∈ (⋃ k : Fin m, stripVertices (S k)))
    (hSmemP₂ : ∀ v ∈ P₂', v ∈ (⋃ k : Fin m, stripVertices (S k)))
    (hTmemQ₁ : ∀ v ∈ Q₁', v ∈ (⋃ k : Fin n, stripVertices (T k)))
    (hanti : Gx.IsAntiCompleteBetween {v : V | v ∈ P₁'} {v : V | v ∈ P₂'})
    (haPp : a ∈ Pp) (hcQ : c ∈ Q₁') (hac : Gx.Adj a c)
    (hnc : ∀ u ∈ Pp, u ≠ a → ¬ Gx.Adj u c)
    (hcases : Pp = P₁' ∧ Pp' = P₂' ∨ Pp = P₂' ∧ Pp' = P₁')
    (hRpath : IsPathFrom Gx R r₁ r₂) (hRF : ∀ v ∈ R, v ∈ F)
    (hcopy : ∀ w ∈ ({v : V | v ∈ Pp'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'} : Set V),
      (Gx.Adj r₁ w ↔ Gx.Adj a w))
    (hanticR : Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
      ({v : V | v ∈ Pp'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'}))
    (hw2 : ∃ w ∈ ({v : V | v ∈ Pp} \ {a} : Set V), Gx.Adj r₂ w) : False := by
  obtain ⟨w, ⟨hwPp, hwa⟩, hadjw⟩ := hw2
  obtain ⟨hr₁R, hr₂R⟩ := isPathFrom_ends_mem hRpath
  have hSPp : ∀ u ∈ Pp, u ∈ (⋃ k : Fin m, stripVertices (S k)) := by
    rcases hcases with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hantiPp : ∀ u ∈ Pp, ∀ z ∈ Pp', ¬ Gx.Adj u z := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun _ hu _ hz => hanti hu hz
    · exact fun _ hu _ hz h => hanti hz hu h.symm
  have hcAtt : c ∈ attachments Gx {v : V | v ∈ R} (striationVertices S T) :=
    ⟨Set.mem_union_right _ (hTmemQ₁ c hcQ), r₁, hr₁R,
      ((hcopy c (Or.inl (Or.inr hcQ))).mpr hac).symm⟩
  have hwAtt : w ∈ attachments Gx {v : V | v ∈ R} (striationVertices S T) :=
    ⟨Set.mem_union_left _ (hSPp w hwPp), r₂, hr₂R, hadjw.symm⟩
  have heq : {v : V | v ∈ R} = F := minimal_eq_of_nonlocal_subset hF hmin hRF
    (connectedSet_setOf_mem_of_isPathList hRpath.isPathList)
    (fun ⟨_, _, hcomp3⟩ => hnc w hwPp hwa
      (hcomp3 ⟨hwAtt, hSPp w hwPp⟩ ⟨hcAtt, hTmemQ₁ c hcQ⟩))
  have hnoedge : ∀ f ∈ R, ∀ z ∈ Pp', ¬ Gx.Adj f z := by
    intro f hf z hz
    by_cases hfr : f = r₁
    · rw [hfr, hcopy z (Or.inl (Or.inl hz))]; exact hantiPp a haPp z hz
    · exact hanticR ⟨hf, hfr⟩ (Or.inl (Or.inl hz))
  rcases hcases with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨-, f, hfF, hadj⟩ := hv₂X
    exact hnoedge f (heq.symm.subset hfF) v₂ hv₂P hadj.symm
  · obtain ⟨-, f, hfF, hadj⟩ := hv₁X
    exact hnoedge f (heq.symm.subset hfF) v₁ hv₁P hadj.symm

omit [DecidableEq V] [Fintype V] in
/-- Outcome 3 of the knot attachment theorem cannot occur when `F` has attachments on both `P₁'`
and `P₂'`. -/
private lemma false_of_two_strips_out3 [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hF : ConnectedLocalSet Gx S T F) (hmin : SmallerSubsetsLocal Gx S T F)
    {j : Fin n} {Q₁ : List V} (hQ₁ : IsSRung Gxᶜ (T j) Q₁)
    {P₁' P₂' Q₁' Q₂' Pp Pp' R : List V} {v₁ v₂ a b r₁ r₂ : V}
    (mQ₁ : ∀ v : V, v ∈ Q₁' ↔ v ∈ Q₁)
    (hv₁X : v₁ ∈ attachments Gx F (striationVertices S T)) (hv₁P : v₁ ∈ P₁')
    (hv₂X : v₂ ∈ attachments Gx F (striationVertices S T)) (hv₂P : v₂ ∈ P₂')
    (hVQ₁ : ∀ v ∈ Q₁', v ∈ striationVertices S T)
    (hanti : Gx.IsAntiCompleteBetween {v : V | v ∈ P₁'} {v : V | v ∈ P₂'})
    (haPp : a ∈ Pp) (hbPp : b ∈ Pp)
    (hcases : Pp = P₁' ∧ Pp' = P₂' ∨ Pp = P₂' ∧ Pp' = P₁')
    (hcover : ∀ u ∈ Q₁', Gx.Adj u a ∨ Gx.Adj u b)
    (hRpath : IsPathFrom Gx R r₁ r₂) (hRF : ∀ v ∈ R, v ∈ F)
    (hcopy₁ : ∀ w ∈ ({v : V | v ∈ Pp'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'} : Set V),
      (Gx.Adj r₁ w ↔ Gx.Adj a w))
    (hcopy₂ : ∀ w ∈ ({v : V | v ∈ Pp'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'} : Set V),
      (Gx.Adj r₂ w ↔ Gx.Adj b w))
    (hanticR : Gx.IsAntiCompleteBetween {v : V | v ∈ interior R}
      ({v : V | v ∈ Pp'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'})) : False := by
  obtain ⟨hr₁R, hr₂R⟩ := isPathFrom_ends_mem hRpath
  have hantiPp : ∀ u ∈ Pp, ∀ z ∈ Pp', ¬ Gx.Adj u z := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun _ hu _ hz => hanti hu hz
    · exact fun _ hu _ hz h => hanti hz hu h.symm
  have hQ₁att : ∀ u ∈ Q₁', u ∈ attachments Gx {v : V | v ∈ R} (striationVertices S T) := by
    intro u hu
    rcases hcover u hu with h | h
    · exact ⟨hVQ₁ u hu, r₁, hr₁R, ((hcopy₁ u (Or.inl (Or.inr hu))).mpr h.symm).symm⟩
    · exact ⟨hVQ₁ u hu, r₂, hr₂R, ((hcopy₂ u (Or.inl (Or.inr hu))).mpr h.symm).symm⟩
  have heq : {v : V | v ∈ R} = F := minimal_eq_of_nonlocal_subset hF hmin hRF
    (connectedSet_setOf_mem_of_isPathList hRpath.isPathList)
    (fun ⟨_, hrung, _⟩ => by
      obtain ⟨v, hvQ, hvnot⟩ := hrung j Q₁ hQ₁
      exact hvnot (hQ₁att v ((mQ₁ v).mpr hvQ)))
  have hnoedge : ∀ f ∈ R, ∀ z ∈ Pp', ¬ Gx.Adj f z := by
    intro f hf z hz
    by_cases hfr₁ : f = r₁
    · rw [hfr₁, hcopy₁ z (Or.inl (Or.inl hz))]; exact hantiPp a haPp z hz
    by_cases hfr₂ : f = r₂
    · rw [hfr₂, hcopy₂ z (Or.inl (Or.inl hz))]; exact hantiPp b hbPp z hz
    · exact hanticR ((mem_interior_iff_of_pathFrom hRpath).mpr ⟨hf, hfr₁, hfr₂⟩)
        (Or.inl (Or.inl hz))
  rcases hcases with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · obtain ⟨-, f, hfF, hadj⟩ := hv₂X
    exact hnoedge f (heq.symm.subset hfF) v₂ hv₂P hadj.symm
  · obtain ⟨-, f, hfF, hadj⟩ := hv₁X
    exact hnoedge f (heq.symm.subset hfF) v₁ hv₁P hadj.symm

omit [DecidableEq V] [Fintype V] in
/-- A minimal nonlocal connected set cannot have attachments on two distinct strips `S i` and
`S i'` with `i < i'`. -/
private theorem false_of_attachments_meet_two_strips [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F)
    (i i' : Fin m) (hlt : i < i')
    (hi : (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty)
    (hi' : (attachments Gx F (striationVertices S T) ∩ stripVertices (S i')).Nonempty) :
    False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hberge, hnoenl, hnoover, hnoovercompl, hmax⟩ := id hs
  have hL : IsStriation Gx S T := hmax.1
  have hne : i ≠ i' := ne_of_lt hlt
  obtain ⟨hstrip, hantis, -, -, -, -, -, -, -, -, -, -, htwist, -⟩ := id hL
  obtain ⟨j, j', hjj, htw⟩ := htwist i i' hlt
  obtain ⟨v₁, hv₁X, hv₁S⟩ := hi
  obtain ⟨P₁, hP₁, hv₁P⟩ := exists_sRung_mem_of_isStrip (hstrip i) hv₁S
  obtain ⟨v₂, hv₂X, hv₂S⟩ := hi'
  obtain ⟨P₂, hP₂, hv₂P⟩ := exists_sRung_mem_of_isStrip (hstrip i') hv₂S
  obtain ⟨Q₁, hQ₁⟩ := exists_sRung_of_isStrip (hantis j : IsStrip Gxᶜ (T j))
  obtain ⟨Q₂, hQ₂⟩ := exists_sRung_of_isStrip (hantis j' : IsStrip Gxᶜ (T j'))
  obtain ⟨P₁', P₂', Q₁', Q₂', e₁, e₂, e₃, e₄, hknot⟩ :=
    exists_knot_of_twist hL hne hjj htw hP₁ hP₂ hQ₁ hQ₂
  have mP₁ := mem_iff_of_eq_or_reverse e₁; have mP₂ := mem_iff_of_eq_or_reverse e₂
  have mQ₁ := mem_iff_of_eq_or_reverse e₃; have mQ₂ := mem_iff_of_eq_or_reverse e₄
  have hSmemP₁ : ∀ v ∈ P₁', v ∈ (⋃ k : Fin m, stripVertices (S k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨i, mem_stripVertices_of_isSRung hP₁ ((mP₁ v).mp hv)⟩
  have hSmemP₂ : ∀ v ∈ P₂', v ∈ (⋃ k : Fin m, stripVertices (S k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨i', mem_stripVertices_of_isSRung hP₂ ((mP₂ v).mp hv)⟩
  have hTmemQ₁ : ∀ v ∈ Q₁', v ∈ (⋃ k : Fin n, stripVertices (T k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨j, mem_stripVertices_of_isSRung hQ₁ ((mQ₁ v).mp hv)⟩
  have hTmemQ₂ : ∀ v ∈ Q₂', v ∈ (⋃ k : Fin n, stripVertices (T k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨j', mem_stripVertices_of_isSRung hQ₂ ((mQ₂ v).mp hv)⟩
  let K : Set V := {v : V | v ∈ P₁'} ∪ {v : V | v ∈ P₂'} ∪ {v : V | v ∈ Q₁'} ∪ {v : V | v ∈ Q₂'}
  have hFK : F ⊆ Kᶜ := fun f hf hfK => hF.1 hf (by
    rcases hfK with ((hv | hv) | hv) | hv
    · exact Set.mem_union_left _ (hSmemP₁ f hv)
    · exact Set.mem_union_left _ (hSmemP₂ f hv)
    · exact Set.mem_union_right _ (hTmemQ₁ f hv)
    · exact Set.mem_union_right _ (hTmemQ₂ f hv))
  have hnl : ¬ LocalForKnot Gx P₁' P₂' Q₁' Q₂' (attachments Gx F K) := by
    rintro ⟨hd | hd, -, -, -⟩
    · exact Set.disjoint_left.mp hd ⟨Or.inl (Or.inl (Or.inl ((mP₁ v₁).mpr hv₁P))), hv₁X.2⟩
        ((mP₁ v₁).mpr hv₁P)
    · exact Set.disjoint_left.mp hd ⟨Or.inl (Or.inl (Or.inr ((mP₂ v₂).mpr hv₂P))), hv₂X.2⟩
        ((mP₂ v₂).mpr hv₂P)
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hp1, hp2, hq1, hq2,
    -, -, -, -, -, -, l1, l2, l3, l4, hanti, -, E11, -, E21, -, N11, N12, N21, N22⟩ := id hknot
  obtain ⟨ha₁P, hb₁P⟩ := isPathFrom_ends_mem hp1; obtain ⟨ha₂P, hb₂P⟩ := isPathFrom_ends_mem hp2
  obtain ⟨hx₁Q, hy₁Q⟩ := isPathFrom_ends_mem hq1
  have hab₁ := isPathFrom_ends_ne hp1 l1; have hab₂ := isPathFrom_ends_ne hp2 l2
  have hxy₁ := isPathFrom_ends_ne hq1 l3
  have key : ∀ f ∈ F, ∀ u ∈ P₁', ∀ w ∈ P₂', Gx.Adj f u → Gx.Adj f w → False :=
    fun f hf u hu w hw hfu hfw => hne ((hF.2.2 f hf).1 i i'
      ⟨u, ⟨hfu, Set.mem_union_left _ (hSmemP₁ u hu)⟩,
        mem_stripVertices_of_isSRung hP₁ ((mP₁ u).mp hu)⟩
      ⟨w, ⟨hfw, Set.mem_union_left _ (hSmemP₂ w hw)⟩,
        mem_stripVertices_of_isSRung hP₂ ((mP₂ w).mp hw)⟩)
  rcases attachment_outcomes_of_nonlocal_knot Gx hberge P₁' P₂' Q₁' Q₂'
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hp1 hp2 hq1 hq2 K rfl hnoenl hnoover hnoovercompl
      F hFK hF.2.1 hnl with h1 | h2 | h3 | h4
  · obtain ⟨f, hfF, -, ⟨u, ⟨huN, -⟩, huP⟩, ⟨w, ⟨hwN, -⟩, hwP⟩, -⟩ := h1
    exact key f hfF u huP w hwP huN hwN
  · obtain ⟨a, P, P', hcase, R, r₁, r₂, hRpath, hRF, hcopy, hanticR, hw2, -⟩ := h2
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h
    · exact false_of_two_strips_out2 hF hmin hv₁X ((mP₁ v₁).mpr hv₁P) hv₂X ((mP₂ v₂).mpr hv₂P)
        hSmemP₁ hSmemP₂ hTmemQ₁ hanti ha₁P hx₁Q (adj_of_knotNonadj hab₁ hxy₁ hx₁Q N11).symm
        (edge_end hxy₁ E11) (Or.inl ⟨rfl, rfl⟩) hRpath hRF hcopy hanticR hw2
    · exact false_of_two_strips_out2 hF hmin hv₁X ((mP₁ v₁).mpr hv₁P) hv₂X ((mP₂ v₂).mpr hv₂P)
        hSmemP₁ hSmemP₂ hTmemQ₁ hanti hb₁P hy₁Q
        (adj_of_knotNonadj hab₁.symm hxy₁.symm hy₁Q (knotNonadj_swap N11)).symm
        (edge_end hxy₁.symm (swap_E E11)) (Or.inl ⟨rfl, rfl⟩) hRpath hRF hcopy hanticR hw2
    · exact false_of_two_strips_out2 hF hmin hv₁X ((mP₁ v₁).mpr hv₁P) hv₂X ((mP₂ v₂).mpr hv₂P)
        hSmemP₁ hSmemP₂ hTmemQ₁ hanti ha₂P hx₁Q (adj_of_knotNonadj hab₂ hxy₁ hx₁Q N21).symm
        (edge_end hxy₁ E21) (Or.inr ⟨rfl, rfl⟩) hRpath hRF hcopy hanticR hw2
    · exact false_of_two_strips_out2 hF hmin hv₁X ((mP₁ v₁).mpr hv₁P) hv₂X ((mP₂ v₂).mpr hv₂P)
        hSmemP₁ hSmemP₂ hTmemQ₁ hanti hb₂P hy₁Q
        (adj_of_knotNonadj hab₂.symm hxy₁.symm hy₁Q (knotNonadj_swap N21)).symm
        (edge_end hxy₁.symm (swap_E E21)) (Or.inr ⟨rfl, rfl⟩) hRpath hRF hcopy hanticR hw2
  · obtain ⟨a, b, P, P', hcase, R, r₁, r₂, hRpath, hRF, -, hcopy₁, hcopy₂, hanticR, -⟩ := h3
    have hVQ₁ : ∀ v ∈ Q₁', v ∈ striationVertices S T :=
      fun v hv => Set.mem_union_right _ (hTmemQ₁ v hv)
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    · exact false_of_two_strips_out3 hF hmin hQ₁ mQ₁ hv₁X ((mP₁ v₁).mpr hv₁P) hv₂X
        ((mP₂ v₂).mpr hv₂P) hVQ₁ hanti ha₁P hb₁P (Or.inl ⟨rfl, rfl⟩)
        (adj_or_adj_of_knotNonadj hab₁ hxy₁ N11) hRpath hRF hcopy₁ hcopy₂ hanticR
    · exact false_of_two_strips_out3 hF hmin hQ₁ mQ₁ hv₁X ((mP₁ v₁).mpr hv₁P) hv₂X
        ((mP₂ v₂).mpr hv₂P) hVQ₁ hanti hb₁P ha₁P (Or.inl ⟨rfl, rfl⟩)
        (fun u hu => (adj_or_adj_of_knotNonadj hab₁ hxy₁ N11 u hu).symm)
        hRpath hRF hcopy₁ hcopy₂ hanticR
    · exact false_of_two_strips_out3 hF hmin hQ₁ mQ₁ hv₁X ((mP₁ v₁).mpr hv₁P) hv₂X
        ((mP₂ v₂).mpr hv₂P) hVQ₁ hanti ha₂P hb₂P (Or.inr ⟨rfl, rfl⟩)
        (adj_or_adj_of_knotNonadj hab₂ hxy₁ N21) hRpath hRF hcopy₁ hcopy₂ hanticR
    · exact false_of_two_strips_out3 hF hmin hQ₁ mQ₁ hv₁X ((mP₁ v₁).mpr hv₁P) hv₂X
        ((mP₂ v₂).mpr hv₂P) hVQ₁ hanti hb₂P ha₂P (Or.inr ⟨rfl, rfl⟩)
        (fun u hu => (adj_or_adj_of_knotNonadj hab₂ hxy₁ N21 u hu).symm)
        hRpath hRF hcopy₁ hcopy₂ hanticR
  · obtain ⟨x, y, Q', hcase, f, hfF, hcopy, -⟩ := h4
    exact false_of_knot_copy_antipath_end hp1 hp2 hq1 hq2 l1 l2 l3 l4 N11 N12 N21 N22
      key hfF hcase hcopy

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationHypotheses`, let `F` satisfy `ConnectedLocalSet` and
`SmallerSubsetsLocal`, with attachments that are not local. If the attachments of `F` meet the
strips `Sᵢ` and `Sᵢ'`, then `i = i'`. -/
theorem eq_of_attachments_meet_strips [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F)
    (i i' : Fin m)
    (hi : (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty)
    (hi' : (attachments Gx F (striationVertices S T) ∩ stripVertices (S i')).Nonempty) :
    i = i' := by
  classical
  have := Fintype.ofFinite V
  rcases lt_trichotomy i i' with h | h | h
  · exact (false_of_attachments_meet_two_strips hs hF hmin i i' h hi hi').elim
  · exact h
  · exact (false_of_attachments_meet_two_strips hs hF hmin i' i h hi' hi).elim

/-! ### No antirung lies inside the attachments -/

omit [DecidableEq V] [Fintype V] in
/-- If `F` has no neighbours on any strip and covers an antirung `Q`, then `F` is the vertex set
of an odd path. -/
private theorem no_strip_attachment_path [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F)
    (hno : ∀ i, Gx.IsAntiCompleteBetween F (stripVertices (S i)))
    {j : Fin n} {Q : List V} (hQ : IsSRung Gxᶜ (T j) Q)
    (hQall : ∀ v ∈ Q, v ∈ attachments Gx F (striationVertices S T)) :
    ∃ R : List V, ∃ r s : V, IsPathFrom Gx R r s ∧ Odd (pathLength R) ∧
      {v : V | v ∈ R} = F := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hberge, hnoenl, hnoover, hnoovercompl, hmax⟩ := id hs
  have hL := hmax.1
  obtain ⟨hstrips, hantis, -, -, -, -, -, hm, -⟩ := id hL
  let i : Fin m := ⟨0, by omega⟩
  obtain ⟨i', j', hii', hjj', htw⟩ := exists_twist_through hL i j
  obtain ⟨P₀, hP₀⟩ := exists_sRung_of_isStrip (hstrips i)
  obtain ⟨P₀', hP₀'⟩ := exists_sRung_of_isStrip (hstrips i')
  obtain ⟨Q₀', hQ₀'⟩ := exists_sRung_of_isStrip (hantis j')
  obtain ⟨P₁, P₂, Q₁, Q₂, eP₁, eP₂, eQ₁, eQ₂, hknot⟩ :=
    exists_knot_of_twist hL hii' hjj' htw hP₀ hP₀' hQ hQ₀'
  have mP₁ := mem_iff_of_eq_or_reverse eP₁; have mP₂ := mem_iff_of_eq_or_reverse eP₂
  have mQ₁ := mem_iff_of_eq_or_reverse eQ₁; have mQ₂ := mem_iff_of_eq_or_reverse eQ₂
  have hP₁S : ∀ v ∈ P₁, v ∈ stripVertices (S i) :=
    fun v hv => mem_stripVertices_of_isSRung hP₀ ((mP₁ v).mp hv)
  have hP₂S : ∀ v ∈ P₂, v ∈ stripVertices (S i') :=
    fun v hv => mem_stripVertices_of_isSRung hP₀' ((mP₂ v).mp hv)
  have hQ₁L : ∀ v ∈ Q₁, v ∈ striationVertices S T :=
    fun v hv => mem_striationVertices_of_isSRung' hQ ((mQ₁ v).mp hv)
  let K : Set V := {v | v ∈ P₁} ∪ {v | v ∈ P₂} ∪ {v | v ∈ Q₁} ∪ {v | v ∈ Q₂}
  have hKL : K ⊆ striationVertices S T := fun v hv => by
    rcases hv with ((hv | hv) | hv) | hv
    · exact stripVertices_S_subset S T i (hP₁S v hv)
    · exact stripVertices_S_subset S T i' (hP₂S v hv)
    · exact hQ₁L v hv
    · exact mem_striationVertices_of_isSRung' hQ₀' ((mQ₂ v).mp hv)
  have hnl : ¬ LocalForKnot Gx P₁ P₂ Q₁ Q₂ (attachments Gx F K) := fun hloc =>
    hloc.2.1 (fun v hv => ⟨Or.inl (Or.inr hv), (hQall v ((mQ₁ v).mp hv)).2⟩)
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hp₁, hp₂, hq₁, hq₂,
    -, -, -, -, -, -, l1, l2, l3, l4, -, -, -, -, -, -, N11, N12, N21, N22⟩ := id hknot
  have hab₁ := isPathFrom_ends_ne hp₁ l1; have hab₂ := isPathFrom_ends_ne hp₂ l2
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  have hno₁ : ∀ f ∈ F, ∀ v ∈ P₁, ¬ Gx.Adj f v := fun _ hf _ hv => hno i hf (hP₁S _ hv)
  have hno₂ : ∀ f ∈ F, ∀ v ∈ P₂, ¬ Gx.Adj f v := fun _ hf _ hv => hno i' hf (hP₂S _ hv)
  rcases attachment_outcomes_of_nonlocal_knot Gx hberge P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hp₁ hp₂ hq₁ hq₂ K rfl hnoenl hnoover
      hnoovercompl F (fun f hf hfk => hF.1 hf (hKL hfk)) hF.2.1 hnl with
    h1 | h2 | h3 | h4
  · obtain ⟨f, hf, -, ⟨v, hvN, hvP⟩, -⟩ := h1; exact (hno₁ f hf v hvP hvN.1).elim
  · obtain ⟨a, P, P', hcase, R, r, s, hR, hRF, _, _, ⟨w, hw, hsw⟩, _⟩ := h2
    have hsF := hRF s (mem_of_getLast?_eq_some hR.getLast?_eq)
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h
    · exact (hno₁ s hsF w hw.1 hsw).elim
    · exact (hno₁ s hsF w hw.1 hsw).elim
    · exact (hno₂ s hsF w hw.1 hsw).elim
    · exact (hno₂ s hsF w hw.1 hsw).elim
  · obtain ⟨a, b, P, P', hcase, R, r, s, hR, hRF, hodd, hcopyR, hcopyS, _, _⟩ := h3
    have hcover : ∀ v ∈ Q₁, Gx.Adj v a ∨ Gx.Adj v b := by
      rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      · exact adj_or_adj_of_knotNonadj hab₁ hxy₁ N11
      · exact adj_or_adj_of_knotNonadj hab₁.symm hxy₁.symm (knotNonadj_swap N11)
      · exact adj_or_adj_of_knotNonadj hab₂ hxy₁ N21
      · exact adj_or_adj_of_knotNonadj hab₂.symm hxy₁.symm (knotNonadj_swap N21)
    refine ⟨R, r, s, hR, hodd, minimal_eq_of_nonlocal_subset hF hmin hRF
      (connectedSet_setOf_mem_of_isPathList hR.isPathList) ?_⟩
    intro hloc
    obtain ⟨v, hv, hvnot⟩ := hloc.2.1 j Q hQ
    have hvQ := (mQ₁ v).mpr hv
    refine hvnot ⟨hQ₁L v hvQ, ?_⟩
    rcases hcover v hvQ with hadj | hadj
    · exact ⟨r, mem_of_head?_eq_some hR.head?_eq,
        ((hcopyR v (Or.inl (Or.inr hvQ))).mpr hadj.symm).symm⟩
    · exact ⟨s, mem_of_getLast?_eq_some hR.getLast?_eq,
        ((hcopyS v (Or.inl (Or.inr hvQ))).mpr hadj.symm).symm⟩
  · obtain ⟨x, y, Q', hcase, f, hf, hcopy, _⟩ := h4
    exact (false_of_knot_copy_antipath_end hp₁ hp₂ hq₁ hq₂ l1 l2 l3 l4 N11 N12 N21 N22
      (fun f hf u hu _ _ hfu _ => hno₁ f hf u hu hfu) hf hcase hcopy).elim

omit [DecidableEq V] [Fintype V] in
/-- If every vertex of an antirung is an attachment of `F`, then `F` also has an attachment on
some strip. -/
private theorem exists_strip_attachment_of_antirung [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F)
    {j : Fin n} {Q : List V} (hQ : IsSRung Gxᶜ (T j) Q)
    (hQall : ∀ v ∈ Q, v ∈ attachments Gx F (striationVertices S T)) :
    ∃ i : Fin m,
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty := by
  classical
  have := Fintype.ofFinite V
  by_contra hhit
  have hno : ∀ i, Gx.IsAntiCompleteBetween F (stripVertices (S i)) := by
    intro i f hf v hv hadj
    exact hhit ⟨i, v, ⟨stripVertices_S_subset S T i hv, f, hf, hadj.symm⟩, hv⟩
  obtain ⟨R, r, s, hR, -, hRF⟩ := no_strip_attachment_path hs hF hmin hno hQ hQall
  obtain ⟨hberge, hnoenl, hnoover, hnoovercompl, hmax⟩ := id hs
  obtain ⟨m', n', S', T', hL', hvertices⟩ :=
    exists_striation_on_union_of_attached_antirung hberge hnoenl hnoover hnoovercompl hmax.1 hF.1
      hF.2.1 (fun _F' h1 h2 h3 => minimal_eq_of_nonlocal_subset hF hmin h1 h2 h3) hno hQ
      (fun v hv => (hQall v hv).2)
  have hrF : r ∈ F := hRF.subset (mem_of_head?_eq_some hR.head?_eq)
  apply hmax.2 ⟨m', n', S', T', hL', ?_⟩
  rw [hvertices]
  exact ⟨Set.subset_union_left, fun hback => hF.1 hrF (hback (Or.inr hrF))⟩

omit [Fintype V] [DecidableEq V] in
/-- If attachments meet at most one strip and meet strip `i`, then `F` is anticomplete to every
other strip. -/
private theorem anticomplete_other_strips {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hone : ∀ i i' : Fin m,
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i')).Nonempty → i = i')
    {i : Fin m}
    (hi : (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty) :
    ∀ k, k ≠ i → Gx.IsAntiCompleteBetween F (stripVertices (S k)) := by
  intro k hki f hf v hv hadj
  exact hki (hone k i
    ⟨v, ⟨stripVertices_S_subset S T k hv, f, hf, hadj.symm⟩, hv⟩ hi)

omit [DecidableEq V] [Fintype V] in
/-- If `F` meets strip `i` and covers an antirung `Q`, we obtain an odd path on `F` copying both
ends of `S i`, contradicting maximality of the striation. -/
private theorem false_of_strip_and_covered_antirung [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F)
    (hone : ∀ i i' : Fin m,
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i')).Nonempty → i = i')
    {i : Fin m} {j : Fin n} {Q₀ : List V} (hQ₀ : IsSRung Gxᶜ (T j) Q₀)
    (hi : (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty)
    (hQall : ∀ v ∈ Q₀, v ∈ attachments Gx F (striationVertices S T)) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hberge, hnoenl, hnoover, hnoovercompl, hmax⟩ := id hs
  obtain ⟨R, r, s, a, b, hR, hodd, hRF, ha, hb, hra, hsb, hantiT⟩ :=
    oddPath_copying_rung_ends_of_strip_attachment hberge hnoenl hnoover hnoovercompl hmax.1 hF.1
      hF.2.1 (fun F' h1 h2 h3 => minimal_eq_of_nonlocal_subset hF hmin h1 h2 h3) hone hi hQ₀ hQall
  have hrs : r ≠ s := isPathFrom_ends_ne hR (by obtain ⟨k, hk⟩ := hodd; omega)
  exact false_of_path_copying_both_rung_ends hberge hmax hF.1 i
    (anticomplete_other_strips hone hi) hR hrs (fun _ hv => hRF.subset hv) ha hb hra hsb hantiT

omit [DecidableEq V] [Fintype V] in
/-- Outcome 2 of the knot attachment theorem cannot occur when every vertex of `Q` is an attachment
of `F`. -/
private lemma false_of_covered_antirung_out2 [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hF : ConnectedLocalSet Gx S T F) (hmin : SmallerSubsetsLocal Gx S T F)
    {Q Q₁ Q₂ P P' R : List V} {a c d r₁ r₂ : V}
    (mQ₁ : ∀ v : V, v ∈ Q₁ ↔ v ∈ Q)
    (hcon : ∀ v ∈ Q, v ∈ attachments Gx F (striationVertices S T))
    (hTmemQ₁ : ∀ v ∈ Q₁, v ∈ (⋃ k : Fin n, stripVertices (T k)))
    (hcQ : c ∈ Q₁) (hdQ : d ∈ Q₁) (hac : Gx.Adj a c) (hnad : ¬ Gx.Adj a d)
    (honly : ∀ z ∈ P, z ≠ a → ¬ Gx.Adj z c)
    (hPS : ∀ z ∈ P, z ∈ ⋃ k : Fin m, stripVertices (S k))
    (hR : IsPathFrom Gx R r₁ r₂) (hRF : ∀ z ∈ R, z ∈ F)
    (hcopy : ∀ z ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₁ z ↔ Gx.Adj a z))
    (hantic : Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
      ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}))
    (hwit : ∃ z ∈ ({v : V | v ∈ P} \ {a} : Set V), Gx.Adj r₂ z) : False := by
  obtain ⟨w, ⟨hwP, hwa⟩, hr₂w⟩ := hwit
  obtain ⟨hr₁R, hr₂R⟩ := isPathFrom_ends_mem hR
  have hcatt : c ∈ attachments Gx {z : V | z ∈ R} (striationVertices S T) :=
    ⟨Set.mem_union_right _ (hTmemQ₁ c hcQ), r₁, hr₁R,
      ((hcopy c (Or.inl (Or.inr hcQ))).mpr hac).symm⟩
  have hwatt : w ∈ attachments Gx {z : V | z ∈ R} (striationVertices S T) :=
    ⟨Set.mem_union_left _ (hPS w hwP), r₂, hr₂R, hr₂w.symm⟩
  have heq : {z : V | z ∈ R} = F := minimal_eq_of_nonlocal_subset hF hmin hRF
    (connectedSet_setOf_mem_of_isPathList hR.isPathList)
    (fun ⟨_, _, hcomplete⟩ => honly w hwP hwa
      (hcomplete ⟨hwatt, hPS w hwP⟩ ⟨hcatt, hTmemQ₁ c hcQ⟩))
  obtain ⟨-, f, hfF, hdf⟩ := hcon d ((mQ₁ d).mp hdQ)
  have hfR : f ∈ R := heq.symm.subset hfF
  have hfr₁ : f = r₁ := by
    by_contra hne; exact hantic ⟨hfR, hne⟩ (Or.inl (Or.inr hdQ)) hdf.symm
  exact hnad ((hcopy d (Or.inl (Or.inr hdQ))).mp (hfr₁ ▸ hdf.symm))

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationHypotheses`, let `F` satisfy `ConnectedLocalSet` and
`SmallerSubsetsLocal`. Then every antirung has a vertex that is not an attachment of `F`. -/
theorem exists_not_attachment_of_antirung [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F)
    (j : Fin n) (Q : List V) (hQ : IsSRung Gxᶜ (T j) Q) :
    ∃ v ∈ Q, v ∉ attachments Gx F (striationVertices S T) := by
  classical
  have := Fintype.ofFinite V
  by_contra hcon
  push Not at hcon
  obtain ⟨hberge, hnoenl, hnoover, hnoovercompl, hmax⟩ := id hs
  have hL : IsStriation Gx S T := hmax.1
  have hone : ∀ i i' : Fin m,
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i')).Nonempty → i = i' :=
    fun i i' hi hi' => eq_of_attachments_meet_strips hs hF hmin i i' hi hi'
  obtain ⟨i, u, huX, huS⟩ := exists_strip_attachment_of_antirung hs hF hmin hQ hcon
  obtain ⟨i', j', hii', hjj', htwist⟩ := exists_twist_through hL i j
  obtain ⟨P₀, hP₀, -⟩ := exists_sRung_mem_of_isStrip (hL.1 i) huS
  obtain ⟨P₀', hP₀'⟩ := exists_sRung_of_isStrip (hL.1 i')
  obtain ⟨Q₀', hQ₀'⟩ := exists_sRung_of_isStrip (hL.2.1 j')
  obtain ⟨P₁, P₂, Q₁, Q₂, eP₁, eP₂, eQ₁, eQ₂, hknot⟩ :=
    exists_knot_of_twist hL hii' hjj' htwist hP₀ hP₀' hQ hQ₀'
  have mP₁ := mem_iff_of_eq_or_reverse eP₁; have mP₂ := mem_iff_of_eq_or_reverse eP₂
  have mQ₁ := mem_iff_of_eq_or_reverse eQ₁; have mQ₂ := mem_iff_of_eq_or_reverse eQ₂
  have hSmemP₁ : ∀ v ∈ P₁, v ∈ (⋃ k : Fin m, stripVertices (S k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨i, mem_stripVertices_of_isSRung hP₀ ((mP₁ v).mp hv)⟩
  have hSmemP₂ : ∀ v ∈ P₂, v ∈ (⋃ k : Fin m, stripVertices (S k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨i', mem_stripVertices_of_isSRung hP₀' ((mP₂ v).mp hv)⟩
  have hTmemQ₁ : ∀ v ∈ Q₁, v ∈ (⋃ k : Fin n, stripVertices (T k)) := fun v hv =>
    Set.mem_iUnion.mpr ⟨j, mem_stripVertices_of_isSRung hQ ((mQ₁ v).mp hv)⟩
  let K : Set V := {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}
  have hFK : F ⊆ Kᶜ := fun f hf hfK => hF.1 hf (by
    rcases hfK with ((hv | hv) | hv) | hv
    · exact Set.mem_union_left _ (hSmemP₁ f hv)
    · exact Set.mem_union_left _ (hSmemP₂ f hv)
    · exact Set.mem_union_right _ (hTmemQ₁ f hv)
    · exact mem_striationVertices_of_isSRung' hQ₀' ((mQ₂ f).mp hv))
  have hnl : ¬ LocalForKnot Gx P₁ P₂ Q₁ Q₂ (attachments Gx F K) := fun ⟨_, hnQ₁, _, _⟩ =>
    hnQ₁ (fun v hv => ⟨Or.inl (Or.inr hv), (hcon v ((mQ₁ v).mp hv)).2⟩)
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hp₁, hp₂, hq₁, hq₂,
    -, -, -, -, -, -, l1, l2, l3, l4, -, -, E11, -, E21, -, N11, N12, N21, N22⟩ := id hknot
  obtain ⟨hx₁Q, hy₁Q⟩ := isPathFrom_ends_mem hq₁
  have hab₁ := isPathFrom_ends_ne hp₁ l1; have hab₂ := isPathFrom_ends_ne hp₂ l2
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  have key : ∀ f ∈ F, ∀ v ∈ P₁, ∀ w ∈ P₂, Gx.Adj f v → Gx.Adj f w → False :=
    fun f hf v hv w hw hfv hfw => hii' ((hF.2.2 f hf).1 i i'
      ⟨v, ⟨hfv, Set.mem_union_left _ (hSmemP₁ v hv)⟩,
        mem_stripVertices_of_isSRung hP₀ ((mP₁ v).mp hv)⟩
      ⟨w, ⟨hfw, Set.mem_union_left _ (hSmemP₂ w hw)⟩,
        mem_stripVertices_of_isSRung hP₀' ((mP₂ w).mp hw)⟩)
  rcases attachment_outcomes_of_nonlocal_knot Gx hberge P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hp₁ hp₂ hq₁ hq₂ K rfl hnoenl hnoover hnoovercompl
      F hFK hF.2.1 hnl with h1 | h2 | h3 | h4
  · obtain ⟨f, hfF, -, ⟨v, ⟨hfv, -⟩, hvP⟩, ⟨w, ⟨hfw, -⟩, hwP⟩, -⟩ := h1
    exact key f hfF v hvP w hwP hfv hfw
  · obtain ⟨a, P, P', hcase, R, r₁, r₂, hR, hRF, hcopy, hantic, hwit, -⟩ := h2
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h
    · exact false_of_covered_antirung_out2 hF hmin mQ₁ hcon hTmemQ₁ hx₁Q hy₁Q
        (adj_of_knotNonadj hab₁ hxy₁ hx₁Q N11).symm
        (fun hadj => ((N11 y₁ hy₁Q a (Set.mem_insert _ _)).mpr (Or.inl ⟨rfl, rfl⟩)) hadj.symm)
        (edge_end hxy₁ E11) hSmemP₁ hR hRF hcopy hantic hwit
    · exact false_of_covered_antirung_out2 hF hmin mQ₁ hcon hTmemQ₁ hy₁Q hx₁Q
        (adj_of_knotNonadj hab₁.symm hxy₁.symm hy₁Q (knotNonadj_swap N11)).symm
        (fun hadj => ((N11 x₁ hx₁Q a (Set.mem_insert_of_mem _ rfl)).mpr
          (Or.inr ⟨rfl, rfl⟩)) hadj.symm)
        (edge_end hxy₁.symm (swap_E E11)) hSmemP₁ hR hRF hcopy hantic hwit
    · exact false_of_covered_antirung_out2 hF hmin mQ₁ hcon hTmemQ₁ hx₁Q hy₁Q
        (adj_of_knotNonadj hab₂ hxy₁ hx₁Q N21).symm
        (fun hadj => ((N21 y₁ hy₁Q a (Set.mem_insert _ _)).mpr (Or.inl ⟨rfl, rfl⟩)) hadj.symm)
        (edge_end hxy₁ E21) hSmemP₂ hR hRF hcopy hantic hwit
    · exact false_of_covered_antirung_out2 hF hmin mQ₁ hcon hTmemQ₁ hy₁Q hx₁Q
        (adj_of_knotNonadj hab₂.symm hxy₁.symm hy₁Q (knotNonadj_swap N21)).symm
        (fun hadj => ((N21 x₁ hx₁Q a (Set.mem_insert_of_mem _ rfl)).mpr
          (Or.inr ⟨rfl, rfl⟩)) hadj.symm)
        (edge_end hxy₁.symm (swap_E E21)) hSmemP₂ hR hRF hcopy hantic hwit
  · exact false_of_strip_and_covered_antirung hs hF hmin hone hQ ⟨u, huX, huS⟩ hcon
  · obtain ⟨x, y, Q', hcase, f, hfF, hcopy, -⟩ := h4
    exact false_of_knot_copy_antipath_end hp₁ hp₂ hq₁ hq₂ l1 l2 l3 l4 N11 N12 N21 N22
      key hfF hcase hcopy

/-! ### The one-end copy outcome -/

/-- The second outcome of the attachment theorem for knots. For an end `a` of a path `P` of the
knot, with `P'` the other path, there is a path `R` in `F` from `r₁` to `r₂` with these properties.
The vertex `r₁` has the same neighbours as `a` in `P' ∪ Q₁ ∪ Q₂`, and the rest of `R` has no
neighbours there. The vertex `r₂` has a neighbour in `P` other than `a`, and the rest of `R` has no
neighbours in `P` other than `a`. -/
@[expose] def KnotOneEndCopyOutcome (Gx : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V)
    (a₁ b₁ a₂ b₂ : V) (F : Set V) : Prop :=
  ∃ (a : V) (P P' : List V),
    ((a, P, P') = (a₁, P₁, P₂) ∨ (a, P, P') = (b₁, P₁, P₂) ∨
      (a, P, P') = (a₂, P₂, P₁) ∨ (a, P, P') = (b₂, P₂, P₁)) ∧
    ∃ (R : List V) (r₁ r₂ : V),
      IsPathFrom Gx R r₁ r₂ ∧ (∀ v ∈ R, v ∈ F) ∧
      (∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gx.Adj r₁ w ↔ Gx.Adj a w)) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
        ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
      (∃ w ∈ ({v : V | v ∈ P} \ {a} : Set V), Gx.Adj r₂ w) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₂}) ({v : V | v ∈ P} \ {a})

omit [DecidableEq V] [Fintype V] in
/-- A pair of nonadjacent attachments on a strip and an antistrip yields a path on `F` copying one
rung end on all antistrips. -/
private theorem closing_global_path_gap [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F)
    (hone : ∀ i i' : Fin m,
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i')).Nonempty → i = i')
    (hanti : ∀ (j : Fin n) (Q : List V), IsSRung Gxᶜ (T j) Q →
      ∃ v ∈ Q, v ∉ attachments Gx F (striationVertices S T))
    {i : Fin m} {j : Fin n} {u w : V}
    (hu : u ∈ attachments Gx F (striationVertices S T))
    (hw : w ∈ attachments Gx F (striationVertices S T))
    (huS : u ∈ stripVertices (S i)) (hwT : w ∈ stripVertices (T j))
    (huw : ¬ Gx.Adj u w) :
    ∃ (S₀ : Set V × Set V × Set V) (P R : List V) (a b r s : V),
      (S₀ = S i ∨ S₀ = reverseStrip (S i)) ∧ IsSRung Gx S₀ P ∧
      IsPathFrom Gx P a b ∧ IsPathFrom Gx R r s ∧ {v : V | v ∈ R} = F ∧
      (∃ v ∈ ({v | v ∈ P} \ {a} : Set V), Gx.Adj s v) ∧
      Gx.IsAntiCompleteBetween ({v | v ∈ R} \ {s}) ({v | v ∈ P} \ {a}) ∧
      (∀ j w, w ∈ stripVertices (T j) → (Gx.Adj r w ↔ Gx.Adj a w)) ∧
      (∀ j, Gx.IsAntiCompleteBetween ({v | v ∈ R} \ {r}) (stripVertices (T j))) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hberge, hnoenl, hnoover, hnoovercompl, hmax⟩ := id hs
  have hanti' : ∀ (k : Fin n) (Qx : List V), IsSRung Gxᶜ (T k) Qx →
      ∃ v ∈ Qx, ¬ ∃ f ∈ F, Gx.Adj v f := by
    intro k Qx hQx
    obtain ⟨v, hv, hvnot⟩ := hanti k Qx hQx
    refine ⟨v, hv, fun hex => hvnot ⟨?_, hex⟩⟩
    exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k,
      mem_stripVertices_of_isSRung hQx hv⟩)
  exact path_copying_rung_end_of_nonadj_attachments hberge hnoenl hnoover hnoovercompl
    hmax.1 hF.1 hF.2.1
    (fun F' h1 h2 h3 => minimal_eq_of_nonlocal_subset hF hmin h1 h2 h3) hone hanti'
    hu.2 hw.2 huS hwT huw

omit [DecidableEq V] [Fintype V] in
/-- Under `MaximalStriationHypotheses`, let `F` satisfy `ConnectedLocalSet` and
`SmallerSubsetsLocal`, with attachments that meet at most one strip and contain no whole antirung.
Then no attachment `u` on a rung of `Sᵢ` is nonadjacent to an attachment `w` on an antirung of `Tⱼ`.
This rules out `KnotOneEndCopyOutcome` for `F`. -/
theorem false_of_knotOneEndCopyOutcome [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F)
    (hone : ∀ i i' : Fin m,
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i')).Nonempty → i = i')
    (hanti : ∀ (j : Fin n) (Q : List V), IsSRung Gxᶜ (T j) Q →
      ∃ v ∈ Q, v ∉ attachments Gx F (striationVertices S T))
    {i : Fin m} {j : Fin n} {P₀ Q₀ : List V}
    (hP₀ : IsSRung Gx (S i) P₀)
    (hQ₀ : IsSRung Gxᶜ (T j) Q₀)
    {u w : V} (hu : u ∈ attachments Gx F (striationVertices S T))
    (hw : w ∈ attachments Gx F (striationVertices S T)) (huP : u ∈ P₀) (hwQ : w ∈ Q₀)
    (huw : ¬ Gx.Adj u w) : False := by
  classical
  have := Fintype.ofFinite V
  have huS : u ∈ stripVertices (S i) := mem_stripVertices_of_isSRung hP₀ huP
  have hwT : w ∈ stripVertices (T j) := mem_stripVertices_of_isSRung hQ₀ hwQ
  obtain ⟨S₀, P, R, a, b, r, s, hor, hP, hPend, hR, hRF, hattach, hantiR, hra, hantiT⟩ :=
    closing_global_path_gap hs hF hmin hone hanti hu hw huS hwT huw
  obtain ⟨hberge, -, -, -, hmax⟩ := hs
  exact false_of_path_copying_one_rung_end hberge hmax hF.1 i
    (anticomplete_other_strips hone ⟨u, hu, huS⟩) S₀ hor hP hPend hR
    (fun _ hv => hRF.subset hv) hattach hantiR hra hantiT

end PaperLib.PerfectGraph
end
