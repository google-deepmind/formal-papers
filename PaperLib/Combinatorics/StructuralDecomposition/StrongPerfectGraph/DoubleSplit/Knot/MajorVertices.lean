/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.StripSystem
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.LocalSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.BaseIso
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import Mathlib.Tactic.TypeStar

/-!
# Major vertices for a knot with short antipaths

Let the antipaths of a knot have length one, and let one of its paths be longer. Let `F` be an
anticonnected set off the knot. Suppose that each vertex of `F` misses at most one vertex of every
corner, but that some corner has two vertices that are not complete to `F`. The knot carries an
appearance `L(H)` of `K₄`, so the major attachment theorem applies to `F`. Two of its outcomes are
overshadowed appearances, one needs the graph `K₃,₃`, and one says that `H` has only six vertices,
and then both paths would have length one. In the remaining outcome there are two nonadjacent
vertices `y` and `y'` of `F` and four edges `a, b, c, d` that form a four-cycle on the
branch-vertices of `H`. This file reads this outcome in the knot. The four edges are the ends of the
antipaths, `a` and `c` are the two ends of the same antipath, and `y` and `y'` see the paths as `c`
and `a` do.

## Main definitions

* `Knot.SeesAs`: a vertex that sees the paths as an end of an antipath does

## Main results

* `Knot.exists_seesAs_of_not_subsingleton`: the vertices `y` and `y'`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace Knot

variable {V : Type*} {G : SimpleGraph V} (k : Knot G) {F : Set V}

/-- On the paths of the knot, the vertex `y` has the same neighbours as the end `q j t` of an
antipath. Also `y` sees all ends of the antipaths except possibly `q j t`. -/
structure SeesAs (y : V) (j t : Fin 2) : Prop where
  /-- On the path `P i`, the vertex `y` sees only the end that `q j t` sees. -/
  adj_iff {i : Fin 2} {w : V} : w ∈ k.P i → (G.Adj y w ↔ w = k.p i (t + k.sign i j))
  /-- The vertex `y` sees every end of an antipath other than `q j t`. -/
  eq_of_not_adj {j' t' : Fin 2} : ¬ G.Adj y (k.q j' t') → j' = j ∧ t' = t

/-- Let the corners at the ends `p u` and `p v` of different paths share the vertex `q j t`. Suppose
that `y` sees `p u`, `p v` and the ends of the antipaths other than `q j t`, and that `y` has no
other neighbours on the paths. Then `y` sees the paths as `q j t` does. -/
private theorem seesAs_of_corners {u v : Fin 2 × Fin 2} (huv : u.1 ≠ v.1) {j t : Fin 2}
    (hu : k.q j t ∈ k.corner u) (hv : k.q j t ∈ k.corner v) {y : V} (hyu : G.Adj y (k.p u.1 u.2))
    (hyv : G.Adj y (k.p v.1 v.2))
    (hyP : ∀ i, ∀ w ∈ k.P i, G.Adj y w → w = k.p u.1 u.2 ∨ w = k.p v.1 v.2)
    (hyQ : ∀ j' t', k.q j' t' ≠ k.q j t → G.Adj y (k.q j' t')) : k.SeesAs y j t := by
  have hs : ∀ s t a : Fin 2, t = s + a → s = t + a := by decide
  have hi : ∀ i a b : Fin 2, a ≠ b → i = a ∨ i = b := by decide
  have hu' := hs _ _ _ (k.q_mem_corner_iff.mp hu)
  have hv' := hs _ _ _ (k.q_mem_corner_iff.mp hv)
  refine ⟨fun {i w} hw => ⟨fun h => ?_, ?_⟩, fun {j' t'} h => ?_⟩
  · rcases hyP i w hw h with rfl | rfl
    · obtain rfl := k.eq_of_mem_P hw (k.p_mem _ _)
      rw [← hu']
    · obtain rfl := k.eq_of_mem_P hw (k.p_mem _ _)
      rw [← hv']
  · rintro rfl
    rcases hi i u.1 v.1 huv with rfl | rfl
    · rwa [← hu']
    · rwa [← hv']
  · have he := by_contra fun hne => h (hyQ j' t' hne)
    obtain rfl := k.eq_of_mem_Q (k.q_mem j' t') (he ▸ k.q_mem j t)
    exact ⟨rfl, k.q_injective _ he⟩

/-- Let `x` and `x'` be different vertices of a corner that are ends of antipaths. Then the third
vertex of the corner is the end of a path. -/
private theorem eq_p_of_mem_corner {u : Fin 2 × Fin 2} {x x' z : V} (hx : x ∈ k.corner u)
    (hx' : x' ∈ k.corner u) (hz : z ∈ k.corner u) (hqx : ∃ j t, x = k.q j t)
    (hqx' : ∃ j t, x' = k.q j t) (hne : x ≠ x') (hzx : z ≠ x) (hzx' : z ≠ x') :
    z = k.p u.1 u.2 := by
  have hj : ∀ j j' l : Fin 2, j ≠ j' → l = j ∨ l = j' := by decide
  obtain ⟨j, t, rfl⟩ := hqx
  obtain ⟨j', t', rfl⟩ := hqx'
  rw [q_mem_corner_iff] at hx hx'
  subst hx hx'
  rcases hz with hz | ⟨l, rfl⟩
  · exact hz
  · rcases hj j j' l fun h => hne (h ▸ rfl) with rfl | rfl
    exacts [absurd rfl hzx, absurd rfl hzx']

/-- Each end of an antipath lies in the corner at one of the two ends of a path. -/
private theorem q_mem_corner_or_of_eq {u v : Fin 2 × Fin 2} (h : u.1 = v.1) (hne : u ≠ v)
    (j t : Fin 2) : k.q j t ∈ k.corner u ∨ k.q j t ∈ k.corner v := by
  have hs : ∀ s s' t a : Fin 2, s ≠ s' → t = s + a ∨ t = s' + a := by decide
  rw [q_mem_corner_iff, q_mem_corner_iff, h]
  exact hs _ _ _ _ fun h' => hne (Prod.ext h h')

/-- If one end of an antipath lies in the corner at one end of a path, then the other end lies in
the corner at the other end. -/
private theorem q_add_one_mem_corner {u v : Fin 2 × Fin 2} (h : u.1 = v.1) (hne : u ≠ v)
    {j t : Fin 2} (hv : k.q j t ∈ k.corner v) : k.q j (t + 1) ∈ k.corner u := by
  refine (k.q_mem_corner_or_of_eq h hne j (t + 1)).resolve_right fun h' => ?_
  rw [q_mem_corner_iff] at hv h'
  exact (by decide : ∀ t : Fin 2, t + 1 ≠ t) t (h'.trans hv.symm)

/-- Let the ends `u₁, u₂, u₃, u₄` alternate between the two paths, and let `a, b, c, d` be the
common vertices of consecutive corners. Let `z₃` and `z₄` be the third vertices of the corners at
`u₃` and `u₄`. If `y` sees `a, b, d, z₃, z₄` and no other vertex of the knot except possibly `c`,
then `y` sees the paths as `c` does. -/
private theorem seesAs_of_fourCycle {u₁ u₂ u₃ u₄ : Fin 2 × Fin 2} (h₁₃ : u₁ ≠ u₃) (h₂₄ : u₂ ≠ u₄)
    (h₁₂ : u₁.1 ≠ u₂.1) (h₂₃ : u₂.1 ≠ u₃.1) (h₃₄ : u₃.1 ≠ u₄.1) {a b c d z₃ z₄ y : V}
    (ha : a ∈ k.corner u₁ ∧ a ∈ k.corner u₂) (hb : b ∈ k.corner u₂ ∧ b ∈ k.corner u₃)
    (hc : c ∈ k.corner u₃ ∧ c ∈ k.corner u₄) (hd : d ∈ k.corner u₄ ∧ d ∈ k.corner u₁)
    (hz₃ : z₃ ∈ k.corner u₃) (hz₃b : z₃ ≠ b) (hz₃c : z₃ ≠ c) (hz₄ : z₄ ∈ k.corner u₄)
    (hz₄c : z₄ ≠ c) (hz₄d : z₄ ≠ d) (hsee : ∀ x ∈ ({a, b, d, z₃, z₄} : Set V), G.Adj y x)
    (honly : ∀ x ∈ k.verts, G.Adj y x → x ∈ ({a, b, c, d, z₃, z₄} : Set V)) {j t : Fin 2}
    (hcq : c = k.q j t) : k.SeesAs y j t := by
  have hfst : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide
  have h₁₃' := hfst _ _ _ h₁₂ h₂₃
  have h₂₄' := hfst _ _ _ h₂₃ h₃₄
  have h₄₁ : u₄.1 ≠ u₁.1 := fun h => h₁₂ (h.symm.trans h₂₄'.symm)
  have hq : ∀ {u v x}, u.1 ≠ v.1 → x ∈ k.corner u ∧ x ∈ k.corner v → ∃ j t, x = k.q j t :=
    fun h hx => (k.exists_eq_q_of_mem_corners (fun h' => h (congrArg Prod.fst h')) hx.1 hx.2).2
  -- the corners at the two ends of a path are disjoint
  have hdisj : ∀ {u v x}, u ≠ v → u.1 = v.1 → x ∈ k.corner u → x ∉ k.corner v := fun hne h hx hx' =>
    (k.exists_eq_q_of_mem_corners hne hx hx').1 h
  have hbc : b ≠ c := fun h => hdisj h₂₄ h₂₄' hb.1 (h ▸ hc.2)
  have hcd : c ≠ d := fun h => hdisj h₁₃ h₁₃' hd.2 (h ▸ hc.1)
  obtain rfl := k.eq_p_of_mem_corner hb.2 hc.1 hz₃ (hq h₂₃ hb) (hq h₃₄ hc) hbc hz₃b hz₃c
  obtain rfl := k.eq_p_of_mem_corner hc.2 hd.1 hz₄ (hq h₃₄ hc) (hq h₄₁ hd) hcd hz₄c hz₄d
  subst hcq
  refine k.seesAs_of_corners h₃₄ hc.1 hc.2 (hsee _ (by simp)) (hsee _ (by simp))
    (fun i w hw h => ?_) fun j' t' hne => ?_
  · have hno : ∀ {x}, (∃ j t, x = k.q j t) → w ≠ x := by
      rintro x ⟨j, t, rfl⟩ rfl
      exact k.disjoint i j _ hw (k.q_mem j t)
    rcases honly w (Or.inl ⟨i, hw⟩) h with h | h | h | h | h
    exacts [(hno (hq h₁₂ ha) h).elim, (hno (hq h₂₃ hb) h).elim, (hno ⟨_, _, rfl⟩ h).elim,
      (hno (hq h₄₁ hd) h).elim, h]
  · rcases k.q_mem_corner_or_of_eq h₁₃' h₁₃ j' t' with h | h <;>
      rcases k.q_mem_corner_or_of_eq h₂₄' h₂₄ j' t' with h' | h'
    · exact hsee _ (Or.inl (k.eq_of_mem_corners h₁₂ ⟨h, h'⟩ ha))
    · exact hsee _ (Or.inr (Or.inr (Or.inl (k.eq_of_mem_corners h₄₁ ⟨h', h⟩ hd))))
    · exact hsee _ (Or.inr (Or.inl (k.eq_of_mem_corners h₂₃ ⟨h', h⟩ hb)))
    · exact absurd (k.eq_of_mem_corners h₃₄ ⟨h, h'⟩ hc) hne

/-- If only the edges `a`, `b` and `c` contain a branch-vertex, then `c` is different from `a` and
`b`, since a branch-vertex has degree at least three. -/
private theorem ne_of_incidenceSet_eq {W : Type*} {H : SimpleGraph W} {v : W} {a b c : Sym2 W}
    (hv : v ∈ branchVertices H) (h : H.incidenceSet v = {a, b, c}) : c ≠ a ∧ c ≠ b := by
  classical
  have h3 : 3 ≤ ({a, b, c} : Set (Sym2 W)).encard :=
    h ▸ Set.encard_congr (H.incidenceSetEquivNeighborSet v) ▸ hv
  have h2 : ∀ x y : Sym2 W, ¬ 3 ≤ ({x, y} : Set (Sym2 W)).encard := fun x y => by
    refine not_le.mpr ((Set.encard_insert_le {y} x).trans_lt ?_)
    rw [Set.encard_singleton]
    norm_num
  exact ⟨by rintro rfl; exact h2 _ _ (by simpa using h3),
    by rintro rfl; exact h2 _ _ (by simpa using h3)⟩

/-- Let the edges of `H` at the branch-vertex `ι u` be the vertices of the corner at `u`. Then an
edge between `ι u` and `ι v` is a common vertex of the two corners, and `u` and `v` are ends of
different paths. -/
private theorem mem_corners_of_adj {W : Type*} {H : SimpleGraph W}
    {φ : H.lineGraph ≃g G.induce k.verts} {ι : Fin 2 × Fin 2 → W}
    (hι : IsIncidenceDictionary φ k.corner ι) {u v : Fin 2 × Fin 2} (h : H.Adj (ι u) (ι v)) :
    ((φ ⟨s(ι u, ι v), h⟩ : V) ∈ k.corner u ∧ (φ ⟨s(ι u, ι v), h⟩ : V) ∈ k.corner v) ∧
      u.1 ≠ v.1 := by
  have hu := (hι.mem_iff u ⟨_, h⟩).mp (Sym2.mem_mk_left _ _)
  have hv := (hι.mem_iff v ⟨_, h⟩).mp (Sym2.mem_mk_right _ _)
  exact ⟨⟨hu, hv⟩, (k.exists_eq_q_of_mem_corners (fun h' => h.ne (congrArg ι h')) hu hv).1⟩

/-- Let the edges of `H` at the branch-vertex `ι u` be the vertices of the corner at `u`, and let `ι
u₁, ι u₂, ι u₃, ι u₄` be a four-cycle of `H` whose edge between `ι u₃` and `ι u₄` is the vertex `q j
t`. If the neighbours of `y` are as in `SeesFourCycle`, then `y` sees the paths as `q j t` does. -/
private theorem seesAs_of_seesFourCycle {W : Type*} {H : SimpleGraph W}
    {φ : H.lineGraph ≃g G.induce k.verts} {ι : Fin 2 × Fin 2 → W}
    (hι : IsIncidenceDictionary φ k.corner ι) {u₁ u₂ u₃ u₄ : Fin 2 × Fin 2} (h₁₃ : u₁ ≠ u₃)
    (h₂₄ : u₂ ≠ u₄) (h₁₂ : H.Adj (ι u₁) (ι u₂)) (h₂₃ : H.Adj (ι u₂) (ι u₃))
    (h₃₄ : H.Adj (ι u₃) (ι u₄)) (h₄₁ : H.Adj (ι u₄) (ι u₁))
    {q r : Sym2 W} {y : V} (h : SeesFourCycle φ y (ι u₁) (ι u₂) (ι u₃) (ι u₄) q r) {j t : Fin 2}
    (hc : (φ ⟨s(ι u₃, ι u₄), h₃₄⟩ : V) = k.q j t) : k.SeesAs y j t := by
  have hcor := fun {u v} (h : H.Adj (ι u) (ι v)) => k.mem_corners_of_adj hι h
  have hne : ∀ {e f} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet), e ≠ f →
      (φ ⟨e, he⟩ : V) ≠ φ ⟨f, hf⟩ := fun he hf h h' => h (edge_eq_of_apply_eq φ he hf h')
  have hsee : ∀ {e} (he : e ∈ H.edgeSet), e ∈ ({s(ι u₁, ι u₂), s(ι u₂, ι u₃), s(ι u₄, ι u₁), q,
      r} : Set (Sym2 W)) → G.Adj y (φ ⟨e, he⟩) := fun he h' => (h.sees h').2
  have hq : q ∈ H.incidenceSet (ι u₃) := h.third₃ ▸ by simp
  have hr : r ∈ H.incidenceSet (ι u₄) := h.third₄ ▸ by simp
  obtain ⟨hqb, hqc⟩ := ne_of_incidenceSet_eq (hι.mem_branchVertices _) h.third₃
  obtain ⟨hrc, hrd⟩ := ne_of_incidenceSet_eq (hι.mem_branchVertices _) h.third₄
  refine k.seesAs_of_fourCycle h₁₃ h₂₄ (hcor h₁₂).2 (hcor h₂₃).2 (hcor h₃₄).2 (hcor h₁₂).1
    (hcor h₂₃).1 (hcor h₃₄).1 (hcor h₄₁).1 ((hι.mem_iff u₃ ⟨q, hq.1⟩).mp hq.2)
    (hne _ _ hqb) (hne _ _ hqc) ((hι.mem_iff u₄ ⟨r, hr.1⟩).mp hr.2)
    (hne _ _ hrc) (hne _ _ hrd) ?_ (fun x hx hyx => ?_) hc
  · rintro x (rfl | rfl | rfl | rfl | rfl) <;> exact hsee _ (by simp)
  · obtain ⟨e, he, rfl⟩ := exists_edge φ hx
    rcases h.sees_only ⟨he, hyx⟩ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- If `H` has six vertices and four of them are branch-vertices, then every branch of `H` has
length at most three. -/
private theorem pathLength_le_three {n : ℕ} {H : SimpleGraph (Fin n)} {q : List (Fin n)}
    (hq : IsBranch H q) (hn : n = 6) (hb : (branchVertices H).ncard = 4) : pathLength q ≤ 3 := by
  have hsub : {v | v ∈ interior q} ⊆ (branchVertices H)ᶜ := hq.notMem_branchVertices
  have h := Set.ncard_le_ncard hsub
  rw [ncard_setOf_mem (interior_nodup hq.isTrackList.nodup), length_interior, Set.ncard_compl, hb,
    Nat.card_fin] at h
  rw [pathLength]
  omega

/-- Let `G` be Berge with no overshadowed appearance of `K₄` in `G` or its complement. Let the
antipaths of a knot have length one, and let some path be longer. Let `F` be an anticonnected set
off the knot. Suppose that every vertex of `F` misses at most one vertex of every corner, but some
corner contains two vertices that are not complete to `F`. Then there are nonadjacent vertices `y,
y'` in `F` and an antipath `Q j` such that `y` and `y'` see the paths as the two ends of `Q j` do.
-/
theorem exists_seesAs_of_not_subsingleton [Finite V] (hG : IsBerge G)
    (hQ : ∀ j, pathLength (k.Q j) = 1) (hlong : ∃ i, pathLength (k.P i) ≠ 1)
    (hnoover : ¬ HasOvershadowedAppearance G (⊤ : SimpleGraph (Fin 4)))
    (hnoover' : ¬ HasOvershadowedAppearance Gᶜ (⊤ : SimpleGraph (Fin 4))) (hF : F ⊆ k.vertsᶜ)
    (hanti : AnticonnectedSet G F)
    (hmajor : ∀ f ∈ F, ∀ u, (k.corner u \ G.neighborSet f).Subsingleton)
    (hnot : ¬ ∀ u, (k.corner u \ {x | VertexComplete G x F}).Subsingleton) :
    ∃ y ∈ F, ∃ y' ∈ F, ¬ G.Adj y y' ∧ ∃ j t, k.SeesAs y j t ∧ k.SeesAs y' j (t + 1) := by
  have hP := k.odd_pathLength_P hG
  have hSN := k.isJStripSystem hP hQ
  obtain ⟨n, H, hforms⟩ := exists_formsLineGraph_of_rungs G hG _ (by norm_num) _ _ hSN k.rungChoice
  have happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H k.verts :=
    k.rungUnion_eq hQ ▸ hforms.isAppearance.of_iso_base cornerIso.symm
  obtain ⟨φ⟩ := happ.nonempty_iso
  have hsat := k.saturatesLineGraph_iff hQ happ φ
  have hex := exists_branch_dictionary (by norm_num) hSN hforms
  rw [k.rungUnion_eq hQ] at hex
  obtain ⟨ι, B, hB⟩ := hex φ
  rcases majorAttachmentOutcome_of_not_saturates hG (by norm_num)
      happ.isBipartiteSubdivision φ hanti (fun f hf => ⟨hF hf, (hsat _).mpr (hmajor f hf)⟩)
      (fun h => hnot ((hsat _).mp h)) with
    ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨⟨e⟩, -⟩ | ⟨-, hsix⟩ | ⟨-, -, y, hy, y', hy', hyy', v₁, v₂, v₃, v₄, p, q,
      r, s, hcyc, h, h'⟩
  · exact absurd h hnoover
  · exact absurd h hnoover'
  · simpa using Fintype.card_congr e.toEquiv
  · obtain ⟨i, hi⟩ := hlong
    have hne : ((i, 0) : Fin 2 × Fin 2) ≠ (i, 1) := by simp
    have hle := pathLength_le_three (hB.isBranch hne) (by simpa using hsix)
      (by rw [← hB.range_eq, Set.ncard_range_of_injective hB.injective]; simp)
    rw [hB.pathLength_eq hne, k.pathLength_rung_of_eq (u := (i, 0)) (v := (i, 1)) rfl] at hle
    dsimp only at hle
    obtain ⟨l, hl⟩ := hP i
    omega
  · have hbv := hcyc.branchVertices_eq (by
      rw [← hB.range_eq, Set.ncard_range_of_injective hB.injective]; simp)
    obtain ⟨hnd, h₁₂, h₂₃, h₃₄, h₄₁, -⟩ := hcyc
    have hι : ∀ w ∈ ({v₁, v₂, v₃, v₄} : Set (Fin n)), ∃ u, ι u = w := fun w hw =>
      hB.range_eq.superset (hbv.superset hw)
    obtain ⟨u₁, rfl⟩ := hι v₁ (by simp)
    obtain ⟨u₂, rfl⟩ := hι v₂ (by simp)
    obtain ⟨u₃, rfl⟩ := hι v₃ (by simp)
    obtain ⟨u₄, rfl⟩ := hι v₄ (by simp)
    have h₁₃ : u₁ ≠ u₃ := by rintro rfl; simp at hnd
    have h₂₄ : u₂ ≠ u₄ := by rintro rfl; simp at hnd
    have hdict := hB.toIsIncidenceDictionary
    -- the edges between `ι u₃` and `ι u₄` and between `ι u₁` and `ι u₂` are ends of an antipath
    obtain ⟨hc₁₂, hf₁₂⟩ := k.mem_corners_of_adj hdict h₁₂
    obtain ⟨-, hf₂₃⟩ := k.mem_corners_of_adj hdict h₂₃
    obtain ⟨hc₃₄, hf₃₄⟩ := k.mem_corners_of_adj hdict h₃₄
    have hfst : ∀ {a b c : Fin 2}, a ≠ b → b ≠ c → a = c := by decide
    obtain ⟨-, j, t, hc⟩ := k.exists_eq_q_of_mem_corners
      (fun h => hf₃₄ (congrArg Prod.fst h)) hc₃₄.1 hc₃₄.2
    have ha : (φ ⟨s(ι u₁, ι u₂), h₁₂⟩ : V) = k.q j (t + 1) := k.eq_of_mem_corners hf₁₂ hc₁₂
      ⟨k.q_add_one_mem_corner (hfst hf₁₂ hf₂₃) h₁₃ (hc ▸ hc₃₄.1),
        k.q_add_one_mem_corner (hfst hf₂₃ hf₃₄) h₂₄ (hc ▸ hc₃₄.2)⟩
    exact ⟨y, hy, y', hy', hyy', j, t,
      k.seesAs_of_seesFourCycle hdict h₁₃ h₂₄ h₁₂ h₂₃ h₃₄ h₄₁ h hc,
      k.seesAs_of_seesFourCycle hdict h₁₃.symm h₂₄.symm h₃₄ h₄₁ h₁₂ h₂₃ h' ha⟩

end Knot

end PaperLib.PerfectGraph
