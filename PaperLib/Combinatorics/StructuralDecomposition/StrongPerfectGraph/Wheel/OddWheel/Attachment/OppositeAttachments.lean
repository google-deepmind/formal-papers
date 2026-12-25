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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteTriple
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.MinimalPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.OppositeNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.RimParity

/-!
# Attachments of a connected set

Let `(C, Y)` be a wheel in a graph of the class `F₆`, and let `F` be a connected set off the wheel
with no `Y`-complete vertex. Suppose the attachments of `F` on the rim are mixed: they include two
vertices of opposite wheel parity and two nonadjacent vertices. Then some vertex of `F` extends the
hub, or some vertex of `F` is complete to three consecutive `Y`-complete rim vertices, or there is a
path through `F` that joins the ends of three such vertices.

If any two attachments of opposite wheel parity are adjacent, then the attachments are three
consecutive rim vertices, and the third outcome holds. Otherwise `F` contains a path with mixed
attachments. Take a shortest one. If it is a single vertex, then the theorem on a vertex with rim
neighbours of opposite wheel parity gives the result. If it has an edge, then a path with one vertex
less has mixed attachments, which is impossible.

## Main results

* `wheel_or_triple_of_opposite_attachments`: the three outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 16.2)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V} {π : V → ℕ} {F : Set V}

/-- Suppose the attachments of a connected set `F` on the rim are mixed, and any two of them with
different colours are adjacent. Then the attachments are three consecutive `Y`-complete rim
vertices, and there is a path through `F` that joins the first to the last one. -/
private theorem exists_isTriplePath_of_adj (hC : IsHoleList G C) (h5 : 5 ≤ C.length)
    (hπ : IsParityColouring G C Y π) (hF : ConnectedSet G F)
    (hmix : IsMixed G π (attachments G F {u | u ∈ C}))
    (hadj : ∀ a ∈ attachments G F {u | u ∈ C}, ∀ b ∈ attachments G F {u | u ∈ C},
      π a ≠ π b → G.Adj a b) : ∃ p q r P, IsTriplePath G C Y F p q r P := by
  -- two attachments `p` and `r` of one colour and one attachment `q` of the other colour suffice
  have key : ∀ p ∈ attachments G F {u | u ∈ C}, ∀ q ∈ attachments G F {u | u ∈ C},
      ∀ r ∈ attachments G F {u | u ∈ C}, π q ≠ π p → π r = π p → p ≠ r →
        ∃ p q r P, IsTriplePath G C Y F p q r P := by
    intro p hp q hq r hr hqp hrp hpr
    have hqr : π q ≠ π r := hrp ▸ hqp
    have hrim := hC.isRimNeighbours_of_adj hq.1 hp.1 hr.1 hpr (hadj q hq p hp hqp)
      (hadj q hq r hr hqr)
    obtain ⟨-, hqY, hpY⟩ := (hπ.edge_iff q hq.1 p hp.1 hrim.adj_left).mp hqp
    obtain ⟨-, -, hrY⟩ := (hπ.edge_iff q hq.1 r hr.1 hrim.adj_right).mp hqr
    obtain ⟨P, hP, hPF⟩ := hF.exists_path_interior_in hp.2 hr.2
    refine ⟨p, q, r, P, ⟨hrim, hpY, hqY, hrY⟩, hP, hPF, fun v hv u hu hvu => ?_⟩
    have hu' : u ∈ attachments G F {u | u ∈ C} := ⟨hu, v, hPF v hv, hvu.symm⟩
    by_cases huq : π q = π u
    · refine Or.inr (Or.inl (by_contra fun hne => ?_))
      exact hC.no_four_cycle h5 hp.1 hq.1 hr.1 hu hpr (Ne.symm hne) hrim.adj_left.symm
        hrim.adj_right (hadj r hr u hu' (huq ▸ hqr.symm)) (hadj u hu' p hp (huq ▸ hqp))
    · rcases hrim.eq_or_eq u hu (hadj q hq u hu' huq) with rfl | rfl <;> simp
  obtain ⟨⟨a, ha, b, hb, hab⟩, x, hx, y, hy, hxy, hxyG⟩ := hmix
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ attachments G F {u | u ∈ C}, c ≠ a ∧ c ≠ b := by
    by_contra! hall
    have habG := hadj a ha b hb hab
    by_cases hxa : x = a
    · exact hxyG (hxa ▸ hall y hy (fun hya => hxy (hxa.trans hya.symm)) ▸ habG)
    · by_cases hya : y = a
      · exact hxyG (hya ▸ hall x hx hxa ▸ habG.symm)
      · exact hxy ((hall x hx hxa).trans (hall y hy hya).symm)
  rcases (or_iff_not_imp_left.mpr fun h => hπ.eq_of_ne h hab.symm : π c = π a ∨ π c = π b)
    with h | h
  exacts [key a ha b hb c hc hab.symm h hca.symm, key b hb a ha c hc hab h hcb.symm]

/-- The case where `F` is a single vertex `v`. The theorem on a vertex with rim neighbours of
opposite wheel parity gives a wheel with a larger hub, or three consecutive rim neighbours of `v`.
If `v` has no fourth rim neighbour, then these three are joined by a path through `v`. -/
private theorem outcome_of_vertex [Finite V] (hG : InF6 G) (hw : IsWheel G C Y) {v : V}
    (hv : v ∉ C ∧ v ∉ Y ∧ ¬ VertexComplete G v Y)
    (hπ : IsParityColouring G C Y π) (hmix : IsMixed G π (attachments G {v} {u | u ∈ C})) :
    IsWheel G C (Y ∪ {v}) ∨
    (4 ≤ {c | c ∈ C ∧ G.Adj v c}.ncard ∧ ∃ p q r, IsCompleteTriple G C (Y ∪ {v}) p q r ∧
      ∀ u ∈ C, G.Adj v u → u ≠ p → u ≠ q → u ≠ r → SameWheelParity G C Y u p) ∨
    ∃ p q r P, IsTriplePath G C Y {v} p q r P := by
  have hnbr : ∀ {c}, c ∈ attachments G {v} {u | u ∈ C} → c ∈ C ∧ G.Adj v c := by
    rw [attachments_singleton]
    exact And.symm
  obtain ⟨⟨a, ha, b, hb, hab⟩, x, hx, y, hy, hxy, hxyG⟩ := hmix
  obtain ⟨haC, hva⟩ := hnbr ha
  obtain ⟨hbC, hvb⟩ := hnbr hb
  rcases (rim_neighbours_of_opposite_parity hG hw
    ⟨(hπ.opposite_iff hw.isHoleList haC hbC).mpr hab, hv.1, hv.2.1, hv.2.2, hva, hvb⟩).2 with
    ⟨a₁, a₂, hset, hadj, -⟩ | ⟨p, q, r, htriple, hother⟩ | hw'
  · refine (hxyG ?_).elim
    rcases (Set.ext_iff.mp hset x).mp (hnbr hx) with rfl | rfl <;>
      rcases (Set.ext_iff.mp hset y).mp (hnbr hy) with rfl | rfl
    exacts [absurd rfl hxy, hadj, hadj.symm, absurd rfl hxy]
  · refine Or.inr ?_
    by_cases h4 : 4 ≤ {c | c ∈ C ∧ G.Adj v c}.ncard
    · exact Or.inl ⟨h4, p, q, r, htriple, hother⟩
    · obtain ⟨hvp, -, hvr⟩ := htriple.adj (v := v) (Or.inr rfl)
      have hint : ∀ u ∈ interior [p, v, r], u = v := fun u hu => by simpa [interior] using hu
      refine Or.inr ⟨p, q, r, [p, v, r], htriple.mono Set.subset_union_left,
        ⟨isPathList_of_two_edges htriple.ne hvp.symm hvr (htriple.not_adj hw.isHoleList), rfl,
          rfl⟩, hint, fun w hw u hu hwu => ?_⟩
      by_contra! hne
      exact h4 (htriple.four_le_ncard (Or.inr rfl) hu (hint w hw ▸ hwu) hne.1 hne.2.1 hne.2.2)
  · exact Or.inl hw'

/-- Let `G` be in `F₆`, let `(C, Y)` be a wheel, and let `F` be a connected set off `C` and `Y` with
no `Y`-complete vertex. Suppose the attachments of `F` on the rim include two vertices of opposite
wheel parity and two distinct nonadjacent vertices. Then one of the following holds. Some `v ∈ F`
makes `(C, Y ∪ {v})` a wheel. Or some `v ∈ F` has at least four rim neighbours, and there are three
consecutive rim vertices `p`, `q`, `r`, all `(Y ∪ {v})`-complete, such that every other rim
neighbour of `v` has the same wheel parity as `p`. Or there are three consecutive `Y`-complete rim
vertices `p`, `q`, `r` and a path from `p` to `r` with interior in `F`, whose interior has no rim
neighbours other than `p`, `q`, `r`. This is statement 16.2 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem wheel_or_triple_of_opposite_attachments [Finite V] (hG : InF6 G) (hw : IsWheel G C Y)
    (hF : ConnectedSet G F) (hFC : ∀ f ∈ F, f ∉ C ∧ f ∉ Y ∧ ¬ VertexComplete G f Y)
    (hopp : ∃ a ∈ attachments G F {u | u ∈ C}, ∃ b ∈ attachments G F {u | u ∈ C},
      OppositeWheelParity G C Y a b)
    (hnadj : ∃ a ∈ attachments G F {u | u ∈ C}, ∃ b ∈ attachments G F {u | u ∈ C},
      a ≠ b ∧ ¬ G.Adj a b) :
    (∃ v ∈ F, IsWheel G C (Y ∪ {v})) ∨
    (∃ v ∈ F, 4 ≤ {c | c ∈ C ∧ G.Adj v c}.ncard ∧
      ∃ p q r, IsCompleteTriple G C (Y ∪ {v}) p q r ∧
        ∀ u ∈ C, G.Adj v u → u ≠ p → u ≠ q → u ≠ r → SameWheelParity G C Y u p) ∨
    ∃ p q r P, IsTriplePath G C Y F p q r P := by
  have hC := hw.isHoleList
  have h5 : 5 ≤ C.length := Nat.le_of_succ_le hw.six_le_length
  obtain ⟨π, hπ⟩ := hw.exists_parity_colouring hG.isBerge
  have hmix : IsMixed G π (attachments G F {u | u ∈ C}) :=
    ⟨hopp.imp fun a ⟨ha, b, hb, hab⟩ =>
      ⟨ha, b, hb, (hπ.opposite_iff hC ha.1 hb.1).mp hab⟩, hnadj⟩
  by_cases hadj : ∀ a ∈ attachments G F {u | u ∈ C}, ∀ b ∈ attachments G F {u | u ∈ C},
      π a ≠ π b → G.Adj a b
  · exact Or.inr (Or.inr (exists_isTriplePath_of_adj hC h5 hπ hF hmix hadj))
  push Not at hadj
  obtain ⟨a, ha, b, hb, hab, habG⟩ := hadj
  -- a shortest path in `F` with mixed attachments
  obtain ⟨R, ⟨hR, hRF, hRmix⟩, hmin⟩ := exists_min_nat (fun R : List V => IsPathList G R ∧
      (∀ x ∈ R, x ∈ F) ∧ IsMixed G π (attachments G {x | x ∈ R} {u | u ∈ C})) List.length (by
    obtain ⟨P, hP, h3, hPF, -, ha', hb'⟩ :=
      hF.exists_path_interior_attached (ne_of_apply_ne π hab) habG ha.2 hb.2
    exact ⟨interior P, (hP.isPathList.isPathFrom_interior h3).isPathList, hPF,
      ⟨a, ⟨ha.1, ha'⟩, b, ⟨hb.1, hb'⟩, hab⟩,
      a, ⟨ha.1, ha'⟩, b, ⟨hb.1, hb'⟩, ne_of_apply_ne π hab, habG⟩)
  have hRpos := hR.length_pos
  have hRfg := hR.isPathFrom
  generalize R[0] = f, R[R.length - 1]'(by omega) = g at hRfg
  have htriple : (∃ p q r P, IsTriplePath G C Y {x | x ∈ R} p q r P) →
      ∃ p q r P, IsTriplePath G C Y F p q r P := fun ⟨p, q, r, P, h⟩ => ⟨p, q, r, P, h.mono hRF⟩
  by_cases hfg : f = g
  · -- the path is a single vertex
    subst hfg
    obtain rfl := hRfg.eq_singleton_of_self
    have hfF := hRF f List.mem_cons_self
    simp only [List.mem_singleton, Set.ofPred_eq_eq_singleton] at hRmix htriple
    exact (outcome_of_vertex hG hw (hFC f hfF) hπ hRmix).imp (fun h => ⟨f, hfF, h⟩)
      fun h => h.imp (fun h => ⟨f, hfF, h⟩) htriple
  by_cases hadj : ∀ a ∈ attachments G {x | x ∈ R} {u | u ∈ C},
      ∀ b ∈ attachments G {x | x ∈ R} {u | u ∈ C}, π a ≠ π b → G.Adj a b
  · exact Or.inr (Or.inr (htriple (exists_isTriplePath_of_adj hC h5 hπ
      hR.connectedSet_setOf_mem hRmix hadj)))
  -- otherwise one end of the path can be removed
  push Not at hadj
  obtain ⟨a, ha, b, hb, hab, habG⟩ := hadj
  have h2 := hRfg.two_le_length_of_ends_ne hfg
  have hshort : ∀ {S : List V} {v : V}, IsPathList G S → S.length < R.length →
      (∀ x, x ∈ S ↔ x ∈ R ∧ x ≠ v) →
        ¬ IsMixed G π (attachments G ({x | x ∈ R} \ {v}) {u | u ∈ C}) := by
    intro S v hS hlen hSR hSmix
    refine absurd (hmin S ⟨hS, fun x hx => hRF x ((hSR x).mp hx).1, ?_⟩) (by omega)
    rwa [show {x | x ∈ S} = {x | x ∈ R} \ {v} from Set.ext hSR]
  have hWP : WheelPath G C Y π R f g := ⟨hG, hw, hπ, hRfg, hfg,
    fun x hx => (hFC x (hRF x hx)).1, fun x hx => (hFC x (hRF x hx)).2.2⟩
  rcases hWP.isMixed_or_isMixed ha hb hab habG with hmix | hmix
  · exact (hshort (hR.dropLast h2) (by rw [List.length_dropLast]; omega)
      (fun x => hRfg.mem_dropLast_iff) hmix).elim
  · exact (hshort (hR.tail h2) (by rw [List.length_tail]; omega)
      (fun x => hRfg.mem_tail_iff) hmix).elim

end PaperLib.PerfectGraph
