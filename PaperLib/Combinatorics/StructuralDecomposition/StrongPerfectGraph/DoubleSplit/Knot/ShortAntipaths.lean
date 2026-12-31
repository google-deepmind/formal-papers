/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.LocalSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.StripSystem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.BaseIso
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.MixedRungLengths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.PathAttachment
import Mathlib.Tactic.TypeStar

/-!
# Attachments to a knot with short antipaths

This file proves the attachment theorem for a knot whose antipaths have length one.

In this case the vertex set of the knot carries an appearance of `K₄`, and the knot is a strip
system in which every strip is one rung. Let `F` be a connected set off the knot whose attachments
are not local. If some vertex `f` of `F` misses at most one vertex of every corner, then its
neighbours resolve the knot. Otherwise `f` misses some path `P i`. Then `f` sees all four ends of
the antipaths, and `P i` closes to an odd hole through both ends of one antipath and `f`.

If no vertex of `F` is of this kind, the results on strip systems apply. They give an appearance of
an enlargement of `K₄`, which is excluded, or a path in `F` beside one rung. If this rung is a path
of the knot, then the path in `F` gives the second or the third outcome. If the rung is a single
vertex, then a path of one vertex gives the fourth outcome, and a longer path gives an overshadowed
appearance, which is excluded.

## Main results

* `Knot.attachmentOutcome_of_short_antipaths`: the attachment theorem in this case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace Knot

variable {V : Type*} {G : SimpleGraph V} (k : Knot G) {F : Set V}

/-- Let the antipaths of a knot in a Berge graph have length one. If a vertex off the knot misses at
most one vertex of every corner, then its neighbours resolve the knot. -/
private theorem resolves_of_subsingleton (hG : IsBerge G) (hQ : ∀ j, pathLength (k.Q j) = 1) {f : V}
    (hsat : ∀ u, (k.corner u \ G.neighborSet f).Subsingleton) :
    k.Resolves (G.neighborSet f) := by
  refine (k.resolves_iff hQ).mpr ⟨hsat, ?_⟩
  by_contra! h
  obtain ⟨i, hi⟩ := h
  have hfP : ∀ v ∈ k.P i, ¬ G.Adj f v := hi
  -- the vertex `f` sees all ends of the antipaths
  have hfQ : ∀ j t, G.Adj f (k.q j t) := fun j t => by
    by_contra h
    have hs : ∀ t a : Fin 2, t = t + a + a := by decide
    have he := hsat (i, t + k.sign i j) ⟨Or.inl rfl, hfP _ (k.p_mem _ _)⟩
      ⟨k.q_mem_corner_iff.mpr (hs _ _), h⟩
    exact k.disjoint i j _ (k.p_mem _ _) (he ▸ k.q_mem j t)
  have h₀ : ∀ a : Fin 2, a + a = 0 ∧ a + 1 + a = 1 := by decide
  have hq : ∀ t, k.q 0 t ∉ k.P i := fun t h => k.disjoint i 0 _ h (k.q_mem 0 t)
  have hadj : ∀ t, ∀ x ∈ k.P i, (G.Adj (k.q 0 t) x ↔ x = k.p i (t + k.sign i 0)) := fun t x hx => by
    rw [G.adj_comm, k.adj_iff i 0 t x hx]
  -- the path from one end of `Q 0` along `P i`, closed by `f` and the other end
  have hpath : IsPathFrom G (k.q 0 (k.sign i 0) :: k.P i) (k.q 0 (k.sign i 0)) (k.p i 1) :=
    (k.isPathFrom i).cons ((hadj _ _ (k.p_mem i 0)).mpr (by rw [(h₀ _).1])) (hq _)
      fun x hx hne h => hne (by rw [(hadj _ x hx).mp h, (h₀ _).1])
  have hodd := odd_pathLength_of_two_attachments hG hpath (s := f) (t := k.q 0 (k.sign i 0 + 1))
    (by rw [pathLength_cons]; exact (k.isPathFrom i).isPathList.length_pos) (hfQ 0 _)
    ?_ ?_
  · rw [pathLength_cons, (k.isPathFrom i).isPathList.length_eq_pathLength_add_one] at hodd
    exact Nat.not_even_iff_odd.mpr hodd (k.odd_pathLength_P hG i).add_one
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact iff_of_true (hfQ _ _) rfl
    · exact iff_of_false (hfP x hx) fun h : x = _ => hq _ (h ▸ hx)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact iff_of_false (fun h => (k.adj_q_q_iff hQ).mp h rfl) fun h => hq _ (h ▸ k.p_mem i 1)
    · rw [hadj _ x hx, (h₀ _).2]

/-- Let `P` be a path in `F` that attaches to the knot beside the rung between the two ends `p i s`
and `p i (s + 1)` of a path of odd length. Then `F` has the second or the third outcome. -/
private theorem attachmentOutcome_beside_path (hQ : ∀ j, pathLength (k.Q j) = 1) {i s : Fin 2}
    (hodd : Odd (pathLength (k.P i))) {R P : List V} (hR : ∀ x, x ∈ R ↔ x ∈ k.P i)
    (hlen : pathLength R = pathLength (k.P i)) {p₁ p₂ : V} (hP : IsPathFrom G P p₁ p₂)
    (hPF : ∀ x ∈ P, x ∈ F)
    (h : BranchAlternatives G k.verts (k.corner (i, s) ∩ k.verts) (k.corner (i, s + 1) ∩ k.verts) R
      (k.p i s) (k.p i (s + 1)) P p₁ p₂) : k.AttachmentOutcome F := by
  obtain ⟨hp₁, hp₂⟩ := hP.ends_mem
  have hV : ∀ {w}, w ∈ k.offP i → w ∈ k.verts := fun hw => (k.mem_verts_iff i).mpr (Or.inr hw)
  have hne : ∀ {w} s, w ∈ k.offP i → w ≠ k.p i s := fun s hw h =>
    k.notMem_P_of_mem_offP hw (h ▸ k.p_mem i s)
  have hN : ∀ {w} s, w ∈ k.offP i → (G.Adj (k.p i s) w ↔ w ∈ k.corner (i, s)) := fun s hw =>
    k.adj_p_iff_mem_corner hQ hw
  -- on `P i`, a corner contains only its end
  have hC : ∀ {w s}, w ∈ k.P i → w ∈ k.corner (i, s) → w = k.p i s := fun hw h =>
    ((k.mem_corner_iff_of_mem_P hw).mp h).2
  rcases h with ⟨h₁, ⟨x, ⟨hx, hxs⟩, hadj⟩, hedge⟩ | ⟨h₁, h₂, hedge, hpar⟩ | ⟨-, -, -, heven⟩ |
    ⟨h, -⟩
  · refine Or.inr (Or.inl ⟨i, s, P, p₁, p₂, hPF, ⟨hP, rfl, fun w hw => ?_,
      fun f hf hfp w hw hfw => ?_, ⟨x, (hR x).mp hx, hxs, hadj⟩,
      fun f hf hfp v hv hvs hfv => ?_⟩⟩)
    · rw [hN s hw]
      refine ⟨fun h => ?_, fun h => h₁ w ⟨⟨h, hV hw⟩, hne s hw⟩⟩
      rcases hedge p₁ hp₁ w (hV hw) (hne s hw) h with ⟨-, h, -⟩ | ⟨-, h, -⟩
      exacts [h.1, (k.notMem_P_of_mem_offP hw ((hR w).mp h)).elim]
    · rcases hedge f hf w (hV hw) (hne s hw) hfw with ⟨h, -⟩ | ⟨-, h, -⟩
      exacts [hfp h, k.notMem_P_of_mem_offP hw ((hR w).mp h)]
    · rcases hedge f hf v (Or.inl ⟨i, hv⟩) hvs hfv with ⟨-, h, -⟩ | ⟨h, -⟩
      exacts [hvs (hC hv h.1), hfp h]
  · have hoddP : Odd (pathLength P) := by
      rw [← Nat.not_even_iff_odd, hpar, hlen]
      exact Nat.not_even_iff_odd.mpr hodd
    have hpp : p₁ ≠ p₂ := hP.ends_ne hoddP.pos
    refine Or.inr (Or.inr (Or.inl ⟨i, s, P, p₁, p₂, hPF, ⟨hP, rfl, hoddP, fun w hw => ?_,
      fun w hw => ?_, fun f hf hf₁ hf₂ w hw hfw => ?_⟩, fun f hf w hw hfw => ?_⟩))
    · rw [hN s hw]
      refine ⟨fun h => ?_, fun h => h₁ w ⟨⟨h, hV hw⟩, hne s hw⟩⟩
      rcases hedge p₁ hp₁ w (hV hw) h with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      exacts [h.1, (hpp h).elim, (hne s hw h).elim, (hpp h).elim]
    · rw [hN (s + 1) hw]
      refine ⟨fun h => ?_, fun h => h₂ w ⟨⟨h, hV hw⟩, hne (s + 1) hw⟩⟩
      rcases hedge p₂ hp₂ w (hV hw) h with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      exacts [(hpp h.symm).elim, h.1, (hpp h.symm).elim, (hne (s + 1) hw h).elim]
    · rcases hedge f hf w (hV hw) hfw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      exacts [hf₁ h, hf₂ h, hf₁ h, hf₂ h]
    · rcases hedge f hf w (Or.inl ⟨i, hw⟩) hfw with ⟨h, h', -⟩ | ⟨h, h', -⟩ | h | h
      exacts [Or.inl ⟨h, hC hw h'.1⟩, Or.inr ⟨h, hC hw h'.1⟩, Or.inl h, Or.inr h]
  · exact absurd hodd (Nat.not_odd_iff_even.mpr (hlen ▸ heven))
  · exact absurd (k.p_injective i h) ((by decide : ∀ s : Fin 2, s ≠ s + 1) s)

/-- Let `P` be a path in `F` that attaches to the knot beside the rung between ends `p u` and `p v`
of different paths. This rung is a single vertex, an end of an antipath. If `P` is a single vertex,
then `F` has the fourth outcome. Otherwise there is an overshadowed appearance of `K₄`. -/
private theorem attachmentOutcome_beside_vertex (hG : IsBerge G) (hQ : ∀ j, pathLength (k.Q j) = 1)
    (hnoover : ¬ HasOvershadowedAppearance G (⊤ : SimpleGraph (Fin 4))) (hF : F ⊆ k.vertsᶜ)
    {u v : Fin 2 × Fin 2} (huv : u.1 ≠ v.1) {P : List V} {p₁ p₂ : V} (hPp : IsPathFrom G P p₁ p₂)
    (hPF : ∀ x ∈ P, x ∈ F) (h₁ : ∀ z ∈ k.corner u ∩ k.verts, z ∉ k.rung u v → G.Adj p₁ z)
    (h₂ : ∀ z ∈ k.corner v ∩ k.verts, z ∉ k.rung u v → G.Adj p₂ z)
    (hedge : ∀ x ∈ P, ∀ z ∈ k.verts, z ∉ k.rung u v → G.Adj x z →
      (x = p₁ ∧ z ∈ k.corner u ∩ k.verts) ∨ (x = p₂ ∧ z ∈ k.corner v ∩ k.verts)) :
    k.AttachmentOutcome F := by
  obtain ⟨hp₁, hp₂⟩ := hPp.ends_mem
  have hne : u ≠ v := fun h => huv (congrArg Prod.fst h)
  by_cases hp : p₁ = p₂
  · -- the path is a single vertex, and the rung is the end `k.q j t` of an antipath
    obtain rfl := hp
    obtain ⟨j, t, hr, hu, hv⟩ := k.exists_rung_eq huv
    have hmem : ∀ {z}, z ∈ k.rung u v ↔ z = k.q j t := by simp [hr]
    -- outside the rung, `p₁` is adjacent to exactly the vertices of the two corners
    have hadj : ∀ {z}, z ∈ k.verts → z ≠ k.q j t →
        (G.Adj p₁ z ↔ z ∈ k.corner u ∨ z ∈ k.corner v) := by
      intro z hz hzx
      have hzr := fun h => hzx (hmem.mp h)
      refine ⟨fun h => ?_, fun h => h.elim (fun h => h₁ z ⟨h, hz⟩ hzr) fun h => h₂ z ⟨h, hz⟩ hzr⟩
      exact (hedge p₁ hp₁ z hz hzr h).imp (fun h => h.2.1) fun h => h.2.1
    have hj : ∀ j : Fin 2, j + 1 ≠ j := by decide
    have hs : ∀ s a : Fin 2, s = s + a + a := by decide
    refine Or.inr (Or.inr (Or.inr ⟨j, t, p₁, hPF p₁ hp₁, fun w hw => ?_, k.q j (t + 1),
      k.q_mem _ _, (k.q_injective j).ne (hj t), ?_⟩))
    · rcases hw with hw | ⟨i, hw⟩
      · -- the two corners contain different ends of the other antipath
        rw [hadj (Or.inr ⟨_, hw⟩) fun h => hj j (k.eq_of_mem_Q hw (h ▸ k.q_mem j t))]
        refine iff_of_true ?_ (k.complete j _ (k.q_mem j t) w hw)
        obtain ⟨t', rfl⟩ := (k.mem_Q_iff (hQ _)).mp hw
        exact k.q_mem_corner_or huv (k.q_mem_corner_iff.mpr hu) (k.q_mem_corner_iff.mpr hv) t'
      · -- on each path of the knot, `p₁` and `k.q j t` see the same end only
        have hi : ∀ i a b : Fin 2, a ≠ b → i = a ∨ i = b := by decide
        rw [hadj (Or.inl ⟨i, hw⟩) fun h => k.disjoint i j w hw (h ▸ k.q_mem j t),
          k.mem_corner_iff_of_mem_P hw, k.mem_corner_iff_of_mem_P hw, G.adj_comm,
          k.adj_iff i j t w hw]
        have hu' : u.2 = t + k.sign u.1 j := by rw [hu, ← hs]
        have hv' : v.2 = t + k.sign v.1 j := by rw [hv, ← hs]
        rcases hi i u.1 v.1 huv with rfl | rfl
        · rw [← hu']
          exact ⟨fun h => h.elim (fun h => h.2) fun h => (huv h.1.symm).elim,
            fun h => Or.inl ⟨rfl, h⟩⟩
        · rw [← hv']
          exact ⟨fun h => h.elim (fun h => (huv h.1).elim) fun h => h.2, fun h => Or.inr ⟨rfl, h⟩⟩
    · -- the other end of the antipath is in neither corner
      rw [hadj (Or.inr ⟨j, k.q_mem _ _⟩) ((k.q_injective j).ne (hj t)), k.q_mem_corner_iff,
        k.q_mem_corner_iff, ← hu, ← hv, or_self]
      exact hj t
  · -- a longer path beside a rung with one vertex gives an overshadowed appearance
    refine absurd (HasOvershadowedAppearance.of_iso_base cornerIso.symm ?_) hnoover
    have hr : pathLength (k.rung u v) = 0 := by
      obtain ⟨j, t, hr, -⟩ := k.exists_rung_eq huv
      rw [hr, pathLength_cons, List.length_nil]
    have hV : ∀ {a b x}, a ≠ b → x ∈ k.rung a b → x ∈ k.verts := fun hab hx =>
      k.rungUnion_eq hQ ▸ mem_rungUnion.mpr ⟨_, _, hab, hx⟩
    have hSN := k.isJStripSystem (k.odd_pathLength_P hG) hQ
    refine exists_overshadowed_of_path_beside_zero_rung hG (by norm_num) hSN
      (k.rungChoice.isUVRung u v hne) hr hPp hp (fun x hx h => ?_) fun x hx a b hab hd y hy => ?_
    · obtain ⟨a, b, hab, hx'⟩ := mem_stripSystemVertices_iff.mp h
      exact hF (hPF x hx) (hV hab hx')
    · have hyr : y ∉ k.rung u v := fun h =>
        Set.disjoint_left.mp (hSN.disjoint a b u v hab hne hd) hy h
      have hyV := hV hab hy
      refine ⟨fun h => (hedge x hx y hyV hyr h).imp (And.imp_right And.left)
        (And.imp_right And.left), ?_⟩
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      exacts [h₁ y ⟨h, hyV⟩ hyr, h₂ y ⟨h, hyV⟩ hyr]

/-- Let `G` be Berge, with no appearance of an enlargement of `K₄` in `G` or its complement and no
overshadowed appearance of `K₄` in `G`. Let the antipaths of a knot have length one, and let `F` be
a connected set off the knot whose attachments are not local. Then `F` has one of the four outcomes
of the attachment theorem. -/
theorem attachmentOutcome_of_short_antipaths [Finite V] (hG : IsBerge G)
    (hQ : ∀ j, pathLength (k.Q j) = 1)
    (hnoenl : ¬ EnlargementAppearsInEither G (⊤ : SimpleGraph (Fin 4)))
    (hnoover : ¬ HasOvershadowedAppearance G (⊤ : SimpleGraph (Fin 4))) (hF : F ⊆ k.vertsᶜ)
    (hconn : ConnectedSet G F) (hloc : ¬ k.IsLocal (attachments G F k.verts)) :
    k.AttachmentOutcome F := by
  by_cases hsat : ∃ f ∈ F, ∀ u, (k.corner u \ G.neighborSet f).Subsingleton
  · obtain ⟨f, hf, hsat⟩ := hsat
    exact Or.inl ⟨f, hf, k.resolves_of_subsingleton hG hQ hsat⟩
  have hP := k.odd_pathLength_P hG
  have hU := k.rungUnion_eq hQ
  have hV : ∀ u, k.corner u ∩ k.verts = k.corner u := fun u =>
    Set.inter_eq_left.mpr (k.corner_subset_verts u)
  have hatt : attachments G F k.verts ⊆ k.verts := fun v (hv : v ∈ attachments G F _) => hv.1
  have h := exists_enlargement_or_path_beside_rung hG (by norm_num) (k.isJStripSystem hP hQ)
    k.rungChoice (F := F)
  rw [hU] at h
  rcases h hF hconn (fun h => hloc ((k.isLocal_iff hQ hatt).mpr h))
    (fun f hf h => hsat ⟨f, hf, fun u => hV u ▸ h u⟩) with
    ⟨m, J', hJ', n, H', K', happ, -⟩ | ⟨u, v, huv, P, p₁, p₂, r₁, r₂, hPp, hPF, hr, hr₁, hr₂, h⟩
  · exact absurd (EnlargementAppearsInEither.of_iso_base cornerIso.symm
      ⟨m, J', hJ', Or.inl ⟨n, H', K', happ⟩⟩) hnoenl
  obtain ⟨hr₁R, hr₂R⟩ := hr.ends_mem
  by_cases h' : u.1 = v.1
  · obtain ⟨i, s⟩ := u
    obtain ⟨i', s'⟩ := v
    obtain rfl : i = i' := h'
    obtain rfl : s' = s + 1 :=
      (by decide : ∀ s s' : Fin 2, s ≠ s' → s' = s + 1) s s' fun h => huv (h ▸ rfl)
    have hR := fun x => k.mem_rung_iff_of_eq (u := (i, s)) (v := (i, s + 1)) rfl (x := x)
    obtain rfl := (hr₁ _ ((hR _).mpr (k.p_mem i s))).mp (Or.inl rfl)
    obtain rfl := (hr₂ _ ((hR _).mpr (k.p_mem i (s + 1)))).mp (Or.inl rfl)
    exact k.attachmentOutcome_beside_path hQ (hP i) hR (k.pathLength_rung_of_eq rfl) hPp hPF h
  · rcases h.first_or_off_rung hPp hr₁R hr₂R with ⟨-, ⟨x, ⟨hx, hxr⟩, -⟩, -⟩ | ⟨h₁, h₂, h₃⟩
    · obtain ⟨j, t, hR, -⟩ := k.exists_rung_eq h'
      rw [Set.mem_ofPred_eq, hR, List.mem_singleton] at hx
      rw [hR, List.mem_singleton] at hr₁R
      exact absurd (hx.trans hr₁R.symm) hxr
    · exact k.attachmentOutcome_beside_vertex hG hQ hnoover hF h' hPp hPF h₁ h₂ h₃

end Knot

end PaperLib.PerfectGraph
