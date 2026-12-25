/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import Mathlib.Tactic.TypeStar

/-!
# Tracks through prescribed edge parts

Let `c₁, c₂` be nonadjacent vertices whose deletion leaves `H` connected, and split the edges at
each `cᵢ` into two parts `Aᵢ` and `Bᵢ`. Under connectivity conditions, there is a track whose first
edge is in `A₁`, whose second edge is in `B₁`, and whose last edge is in `A₂` at `c₂`, possibly
after exchanging the two sides.

The part of the track between `c₁` and `c₂` is found first, as a statement about which vertices
reach each other. Let `Xᵢ` be the far ends of the edges in `Aᵢ`. Follow a walk from a far end `y` of
an edge in `B₁` to the first vertex `z` of `X₁ ∪ X₂`. If `z` is in `X₂`, then this walk is the
middle part of the track. If `z` is in `X₁`, then `y` also reaches the far end of some edge at `c₂`
without passing through `z`. That edge is in `B₂` unless the track is found, and then the two walks
together give the middle part of the track with the two sides exchanged.

The middle part is proved for any set `D` of deleted vertices that contains `c₁` and `c₂`, as long
as no other vertex of `D` has a neighbour outside `D`.

## Main results

* `exists_adj_of_connectedSet_compl`: a vertex reaches a neighbour of `c₂` outside `D`
* `exists_reachableIn_through_parts`: the middle part of the track
* `ReachableIn.exists_track_through`: the whole track, given that its middle part exists
* `exists_track_through_edge_parts`: a track through the prescribed parts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {D : Set W} {c₁ c₂ : W}

/-- Let `D` be a set of vertices whose only members with neighbours outside `D` are `c₁` and `c₂`.
If deleting `c₁` and a vertex `a` leaves `H` connected, then every other vertex outside `D` reaches
a neighbour of `c₂` without passing through `D` or `a`. -/
theorem exists_adj_of_connectedSet_compl
    (hD : ∀ d ∈ D, ∀ v ∉ D, H.Adj d v → d = c₁ ∨ d = c₂) (hc₁ : c₁ ∈ D) (hc₂ : c₂ ∈ D)
    (hne : c₁ ≠ c₂) {a y : W} (hconn : ConnectedSet H ({c₁, a} : Set W)ᶜ) (ha : a ∉ D)
    (hy : y ∉ D) (hya : y ≠ a) : ∃ z, H.Adj c₂ z ∧ ReachableIn H (Dᶜ \ {a}) y z := by
  have hca : c₂ ≠ a := fun h => ha (h ▸ hc₂)
  have hyc : y ≠ c₁ := fun h => hy (h ▸ hc₁)
  obtain ⟨z, -, hz, d, hd, hdy, hzd⟩ := (hconn.reachableIn subset_rfl (a := y) (b := c₂)
    (by simp [hyc, hya]) (by simp [hne.symm, hca])).exists_adj_of_mem_of_notMem
    (C := {z | ReachableIn H (Dᶜ \ {a}) y z}) (.refl ⟨hy, hya⟩) fun h => h.mem_right.1 hc₂
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd
  have hdD : d ∈ D := by
    by_contra h
    exact hdy (hz.trans (.of_adj hz.mem_right ⟨h, hd.2⟩ hzd))
  exact ⟨z, ((hD d hdD z hz.mem_right.1 hzd.symm).resolve_left hd.1) ▸ hzd.symm, hz⟩

/-- The case of `exists_reachableIn_through_parts` in which some neighbour of `c₁` outside `D` is
not in `X₁`. -/
private theorem exists_reachableIn_of_left
    (hD : ∀ d ∈ D, ∀ v ∉ D, H.Adj d v → d = c₁ ∨ d = c₂) (hc₁ : c₁ ∈ D) (hc₂ : c₂ ∈ D)
    (hne : c₁ ≠ c₂) (hconn : ConnectedSet H Dᶜ) {X₁ X₂ : Set W} (hX₁ : X₁ ⊆ Dᶜ) (hX₂ : X₂ ⊆ Dᶜ)
    (hne₁ : X₁.Nonempty) (hne₂ : X₂.Nonempty) (hlarge : (X₁ ∪ X₂).Nontrivial)
    (hcompl : ∀ x ∈ X₁, ConnectedSet H ({c₁, x} : Set W)ᶜ)
    {y : W} (hyD : y ∉ D) (hy : H.Adj c₁ y) (hyX : y ∉ X₁) :
    (∃ x₁ ∈ X₁, ∃ x₂ ∈ X₂, ∃ y, H.Adj c₁ y ∧ y ∉ X₁ ∧ ReachableIn H (Dᶜ \ {x₁}) y x₂) ∨
      ∃ x₂ ∈ X₂, ∃ x₁ ∈ X₁, ∃ y, H.Adj c₂ y ∧ y ∉ X₂ ∧ ReachableIn H (Dᶜ \ {x₂}) y x₁ := by
  by_contra! hcon
  obtain ⟨hcon₁, hcon₂⟩ := hcon
  -- `z` is the first vertex of `X₁ ∪ X₂` on a walk from `y`
  obtain ⟨z, hz, hyz⟩ : ∃ z ∈ X₁ ∪ X₂, ∀ w ∈ X₁ ∪ X₂, w ≠ z → ReachableIn H (Dᶜ \ {w}) y z := by
    obtain ⟨x, hx⟩ := id hne₁
    obtain ⟨z, hz, hyz⟩ := (hconn.reachableIn subset_rfl hyD (hX₁ hx)).exists_first_mem
      (D := X₁ ∪ X₂) (Or.inl hx)
    refine ⟨z, hz.2, fun w hw hwz => hyz.mono le_rfl fun v hv => ?_⟩
    rcases hv with rfl | hv
    exacts [⟨hz.1, hwz.symm⟩, ⟨hv.1, fun h => hv.2 (h ▸ hw)⟩]
  -- if `z` is in `X₂`, then it is the only member of `X₁`
  have hz₂ : z ∈ X₂ → ∀ x ∈ X₁, x = z := fun hz₂ x hx => by
    by_contra hxz
    exact hcon₁ x hx z hz₂ y hy hyX (hyz x (Or.inl hx) hxz)
  obtain ⟨x₁, hx₁⟩ := hne₁
  have hz₁ : z ∈ X₁ := hz.elim id fun h => hz₂ h x₁ hx₁ ▸ hx₁
  obtain ⟨x, hx, hxz⟩ : ∃ x ∈ X₂, x ≠ z := by
    by_cases h : z ∈ X₂
    · obtain ⟨x, hx, hxz⟩ := hlarge.exists_ne z
      exact ⟨x, hx.resolve_left fun hx => hxz (hz₂ h x hx), hxz⟩
    · obtain ⟨x, hx⟩ := hne₂
      exact ⟨x, hx, fun hxz => h (hxz ▸ hx)⟩
  -- `y` also reaches a neighbour `y'` of `c₂` without passing through `z` or `x`
  obtain ⟨y', hy', hyy'⟩ := exists_adj_of_connectedSet_compl hD hc₁ hc₂ hne (hcompl z hz₁)
    (hX₁ hz₁) hyD fun h => hyX (h ▸ hz₁)
  have hyx := hcon₁ z hz₁ x hx y hy hyX
  refine hcon₂ x hx z hz₁ y' hy' (fun h => hcon₁ z hz₁ y' h y hy hyX hyy') ?_
  obtain h | ⟨c, hc, d, hdx, hcd⟩ := hyy'.sdiff_or_exists_adj (D := {x})
    fun h => hyx (h ▸ .refl hyy'.mem_left)
  · exact (h.mono le_rfl (Set.sdiff_subset_sdiff_left Set.sdiff_subset)).symm.trans
      (hyz x (Or.inr hx) hxz)
  · rw [Set.mem_singleton_iff.mp hdx] at hcd
    exact absurd ((hc.mono le_rfl Set.sdiff_subset).trans
      (.of_adj hc.mem_right.1 ⟨hX₂ hx, hxz⟩ hcd)) hyx

/-- Let `D` be a set of vertices whose only members with neighbours outside `D` are `c₁` and `c₂`,
and suppose that the other vertices form a connected set. For `i = 1, 2`, let `Xᵢ` be a nonempty set
of vertices outside `D`, and let `Yᵢ` be the neighbours of `cᵢ` outside `D` and `Xᵢ`. Suppose that
`X₁ ∪ X₂` has at least two members, that `Y₁` or `Y₂` is nonempty, and that deleting `cᵢ` and any
member of `Xᵢ` leaves `H` connected. Then some member of `Y₁` reaches some member of `X₂` without
passing through `D` or some member of `X₁`, or the same holds with the two sides exchanged. -/
theorem exists_reachableIn_through_parts
    (hD : ∀ d ∈ D, ∀ v ∉ D, H.Adj d v → d = c₁ ∨ d = c₂) (hc₁ : c₁ ∈ D) (hc₂ : c₂ ∈ D)
    (hne : c₁ ≠ c₂) (hconn : ConnectedSet H Dᶜ) {X₁ X₂ : Set W} (hX₁ : X₁ ⊆ Dᶜ) (hX₂ : X₂ ⊆ Dᶜ)
    (hne₁ : X₁.Nonempty) (hne₂ : X₂.Nonempty) (hlarge : (X₁ ∪ X₂).Nontrivial)
    (hcompl₁ : ∀ x ∈ X₁, ConnectedSet H ({c₁, x} : Set W)ᶜ)
    (hcompl₂ : ∀ x ∈ X₂, ConnectedSet H ({c₂, x} : Set W)ᶜ)
    (hY : ∃ y ∉ D, H.Adj c₁ y ∧ y ∉ X₁ ∨ H.Adj c₂ y ∧ y ∉ X₂) :
    (∃ x₁ ∈ X₁, ∃ x₂ ∈ X₂, ∃ y, H.Adj c₁ y ∧ y ∉ X₁ ∧ ReachableIn H (Dᶜ \ {x₁}) y x₂) ∨
      ∃ x₂ ∈ X₂, ∃ x₁ ∈ X₁, ∃ y, H.Adj c₂ y ∧ y ∉ X₂ ∧ ReachableIn H (Dᶜ \ {x₂}) y x₁ := by
  obtain ⟨y, hyD, ⟨hy, hyX⟩ | ⟨hy, hyX⟩⟩ := hY
  · exact exists_reachableIn_of_left hD hc₁ hc₂ hne hconn hX₁ hX₂ hne₁ hne₂ hlarge hcompl₁ hyD hy
      hyX
  · exact (exists_reachableIn_of_left (fun d hd v hv h => (hD d hd v hv h).symm) hc₂ hc₁ hne.symm
      hconn hX₂ hX₁ hne₂ hne₁ (Set.union_comm X₁ X₂ ▸ hlarge) hcompl₂ hyD hy hyX).symm

/-- Let `D` contain `c₁` and `c₂`, and let `x` be a neighbour of `c₁` outside `D`. If a neighbour
`y` of `c₁` reaches a neighbour `z` of `c₂` without passing through `D` or `x`, then there is a
track `x, c₁, P, c₂` in which `P` runs from `y` to `z` outside `D`. -/
theorem ReachableIn.exists_track_through {x y z : W} (h : ReachableIn H (Dᶜ \ {x}) y z)
    (hc₁ : c₁ ∈ D) (hc₂ : c₂ ∈ D) (hne : c₁ ≠ c₂) (hx : H.Adj c₁ x) (hxD : x ∉ D)
    (hy : H.Adj c₁ y) (hz : H.Adj c₂ z) :
    ∃ P : List W, IsTrackFrom H P y z ∧ (∀ v ∈ P, v ∉ D) ∧
      IsTrackFrom H (x :: c₁ :: (P ++ [c₂])) x c₂ := by
  obtain ⟨P, hP, hPS⟩ := h.exists_isTrackFrom
  refine ⟨P, hP, fun v hv => (hPS v hv).1, IsTrackFrom.cons (hP.cons_concat hy hz.symm
    (fun h => (hPS _ h).1 hc₁) (fun h => (hPS _ h).1 hc₂) hne) hx.symm ?_⟩
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
  exact ⟨hx.ne', fun h => (hPS _ h).2 rfl, fun h => hxD (h ▸ hc₂)⟩

/-- Let `c₁, c₂` be nonadjacent vertices of `H` such that `H` minus both is connected. Split the
edges at each `cᵢ` into `Aᵢ` and `Bᵢ`, with `A₁, A₂` nonempty and one of `B₁, B₂` nonempty. Assume
that deleting the ends of any edge in `A₁ ∪ A₂` leaves `H` connected, and that no vertex meets every
edge of `A₁ ∪ A₂`. Then there is a track with first edge in `A₁`, second edge in `B₁`, last vertex
`c₂` and last edge in `A₂`, or the same with the two sides exchanged. This is statement 5.6 of
Chudnovsky, Robertson, Seymour and Thomas (2006). The second edge of the track meets the first edge
in `c₁`, so the track is written as `a, c₁, P, c₂`, where `P` runs from `b` to `d`. Its first edge
is `c₁a`, its second edge is `c₁b`, and its last edge is `c₂d`. -/
theorem exists_track_through_edge_parts {W : Type*} (H : SimpleGraph W) (c₁ c₂ : W)
    (hnadj : ¬ H.Adj c₁ c₂)
    (hconn : ConnectedSet H (({c₁, c₂} : Set W)ᶜ))
    (A₁ B₁ A₂ B₂ : Set (Sym2 W))
    (hpart₁ : A₁ ∪ B₁ = H.incidenceSet c₁) (hdisj₁ : Disjoint A₁ B₁)
    (hpart₂ : A₂ ∪ B₂ = H.incidenceSet c₂) (hdisj₂ : Disjoint A₂ B₂)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B₁.Nonempty ∨ B₂.Nonempty)
    (hAconn : ∀ e ∈ A₁ ∪ A₂, ∀ u v : W, e = s(u, v) → ConnectedSet H (({u, v} : Set W)ᶜ))
    (hnocover : ¬ ∃ w : W, ∀ e ∈ A₁ ∪ A₂, w ∈ e) :
    (∃ (a b d : W) (P : List W), IsTrackFrom H (a :: c₁ :: (P ++ [c₂])) a c₂ ∧
      IsTrackFrom H P b d ∧ s(c₁, a) ∈ A₁ ∧ s(c₁, b) ∈ B₁ ∧ s(c₂, d) ∈ A₂) ∨
    ∃ (a b d : W) (P : List W), IsTrackFrom H (a :: c₂ :: (P ++ [c₁])) a c₁ ∧
      IsTrackFrom H P b d ∧ s(c₂, a) ∈ A₂ ∧ s(c₂, b) ∈ B₂ ∧ s(c₁, d) ∈ A₁ := by
  -- the far ends of the edges at `c₁` and `c₂`
  have hadj₁ : ∀ x, s(c₁, x) ∈ A₁ ∪ B₁ ↔ H.Adj c₁ x := fun x => by simp [hpart₁]
  have hadj₂ : ∀ x, s(c₂, x) ∈ A₂ ∪ B₂ ↔ H.Adj c₂ x := fun x => by simp [hpart₂]
  have hends₁ : ∀ e ∈ A₁ ∪ B₁, ∃ x, e = s(c₁, x) := fun e he =>
    Sym2.mem_iff_exists.mp (hpart₁ ▸ he :).2
  have hends₂ : ∀ e ∈ A₂ ∪ B₂, ∃ x, e = s(c₂, x) := fun e he =>
    Sym2.mem_iff_exists.mp (hpart₂ ▸ he :).2
  have hoff₁ : ∀ {x}, H.Adj c₁ x → x ∈ ({c₁, c₂} : Set W)ᶜ := by
    rintro x hx (rfl | rfl)
    exacts [hx.ne rfl, hnadj hx]
  have hoff₂ : ∀ {x}, H.Adj c₂ x → x ∈ ({c₁, c₂} : Set W)ᶜ := by
    rintro x hx (rfl | rfl)
    exacts [hnadj hx.symm, hx.ne rfl]
  -- choose an edge `c₁a₁` in `A₁` and an edge `c₂a₂` in `A₂`
  obtain ⟨e₁, he₁⟩ := hA₁
  obtain ⟨a₁, rfl⟩ := hends₁ e₁ (Or.inl he₁)
  obtain ⟨e₂, he₂⟩ := hA₂
  obtain ⟨a₂, rfl⟩ := hends₂ e₂ (Or.inl he₂)
  -- the vertices `c₁` and `c₂` are different, since otherwise `c₁` meets all edges of `A₁ ∪ A₂`
  have hne : c₁ ≠ c₂ := by
    rintro rfl
    refine hnocover ⟨c₁, fun e he => ?_⟩
    obtain ⟨x, rfl⟩ := he.elim (fun h => hends₁ e (Or.inl h)) fun h => hends₂ e (Or.inl h)
    exact Sym2.mem_mk_left _ _
  -- the other ends of these edges do not all coincide
  have hlarge : ({x | s(c₁, x) ∈ A₁} ∪ {x | s(c₂, x) ∈ A₂}).Nontrivial := by
    refine Set.not_subsingleton_iff.mp fun h => hnocover ⟨a₁, ?_⟩
    rintro e (he | he)
    · obtain ⟨x, rfl⟩ := hends₁ e (Or.inl he)
      exact h (Or.inl he₁) (Or.inl he) ▸ Sym2.mem_mk_right _ _
    · obtain ⟨x, rfl⟩ := hends₂ e (Or.inl he)
      exact h (Or.inl he₁) (Or.inr he) ▸ Sym2.mem_mk_right _ _
  -- some vertex `y` is the other end of an edge in `B₁` or `B₂`
  have hY : ∃ y ∉ ({c₁, c₂} : Set W), H.Adj c₁ y ∧ s(c₁, y) ∉ A₁ ∨ H.Adj c₂ y ∧ s(c₂, y) ∉ A₂ := by
    rcases hB with ⟨e, he⟩ | ⟨e, he⟩
    · obtain ⟨y, rfl⟩ := hends₁ e (Or.inr he)
      have hy := (hadj₁ y).mp (Or.inr he)
      exact ⟨y, hoff₁ hy, Or.inl ⟨hy, fun h => Set.disjoint_left.mp hdisj₁ h he⟩⟩
    · obtain ⟨y, rfl⟩ := hends₂ e (Or.inr he)
      have hy := (hadj₂ y).mp (Or.inr he)
      exact ⟨y, hoff₂ hy, Or.inr ⟨hy, fun h => Set.disjoint_left.mp hdisj₂ h he⟩⟩
  -- this gives the vertices `x₁`, `x₂` and `y` of the track, in one of two symmetric cases
  rcases exists_reachableIn_through_parts (H := H) (D := {c₁, c₂}) (c₁ := c₁) (c₂ := c₂)
    (X₁ := {x | s(c₁, x) ∈ A₁}) (X₂ := {x | s(c₂, x) ∈ A₂}) (fun d hd _ _ _ => hd) (by simp)
    (by simp) hne hconn (fun x hx => hoff₁ ((hadj₁ x).mp (Or.inl hx)))
    (fun x hx => hoff₂ ((hadj₂ x).mp (Or.inl hx))) ⟨a₁, he₁⟩ ⟨a₂, he₂⟩ hlarge
    (fun x hx => hAconn _ (Or.inl hx) _ _ rfl) (fun x hx => hAconn _ (Or.inr hx) _ _ rfl) hY with
    ⟨x₁, hx₁, x₂, hx₂, y, hy, hyX, h⟩ | ⟨x₂, hx₂, x₁, hx₁, y, hy, hyX, h⟩
  · have hx := (hadj₁ x₁).mp (Or.inl hx₁)
    obtain ⟨P, hP, -, hT⟩ := h.exists_track_through (by simp) (by simp) hne hx (hoff₁ hx) hy
      ((hadj₂ x₂).mp (Or.inl hx₂))
    exact Or.inl ⟨x₁, y, x₂, P, hT, hP, hx₁, ((hadj₁ y).mpr hy).resolve_left hyX, hx₂⟩
  · have hx := (hadj₂ x₂).mp (Or.inl hx₂)
    obtain ⟨P, hP, -, hT⟩ := h.exists_track_through (by simp) (by simp) hne.symm hx (hoff₂ hx) hy
      ((hadj₁ x₁).mp (Or.inl hx₁))
    exact Or.inr ⟨x₂, y, x₁, P, hT, hP, hx₂, ((hadj₂ y).mpr hy).resolve_left hyX, hx₁⟩

end PaperLib.PerfectGraph
