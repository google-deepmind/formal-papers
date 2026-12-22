/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.MinimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.StripParts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.FromTwist
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A smallest counterexample does not exist

This file finishes the proof that a connected set off a maximal striation, whose vertices have local
neighbourhoods, has local attachments. Take such a set `F`, and suppose every smaller such subset
has local attachments. If the attachments of `F` were not local, they would meet at most one strip
and contain no whole antirung, by the steps proved before. If some attachment on a strip is not
adjacent to some attachment on an antistrip, then `F` is the interior of a path between them. This
path copies one end of a rung on every antistrip, and adding it to the strip of that rung gives a
larger striation. So the attachments on strips are complete to those on antistrips, and the
attachments are local.

## Main results

* `localForStriation_of_smallerSubsetsLocal`: the attachments are local

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
variable {V : Type*}

/-- Outcome 3 of the knot attachment theorem contradicts that `Q₀` has a vertex that is not an
attachment of `F`. -/
private lemma false_of_knot_both_ends_copy_local {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    {j : Fin n} {Q₀ P₁ P₂ Q₁ Q₂ P P' R : List V} {a₁ b₁ a₂ b₂ x₁ y₁ a b r₁ r₂ : V}
    (hQ₀ : IsSRung Gxᶜ (T j) Q₀) (mQ₁ : ∀ v, v ∈ Q₁ ↔ v ∈ Q₀)
    (hVQ₁ : ∀ v ∈ Q₁, v ∈ striationVertices S T)
    (hanti : ∀ (k : Fin n) (Q : List V), IsSRung Gxᶜ (T k) Q →
      ∃ v ∈ Q, v ∉ attachments Gx F (striationVertices S T))
    (hp₁ : IsPathFrom Gx P₁ a₁ b₁) (hp₂ : IsPathFrom Gx P₂ a₂ b₂) (hq₁ : IsPathFrom Gxᶜ Q₁ x₁ y₁)
    (l1 : 1 ≤ pathLength P₁) (l2 : 1 ≤ pathLength P₂) (l3 : 1 ≤ pathLength Q₁)
    (N11 : ∀ u ∈ Q₁, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₁ ∧ u = y₁) ∨ (w = b₁ ∧ u = x₁))))
    (N21 : ∀ u ∈ Q₁, ∀ w ∈ ({a₂, b₂} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₂ ∧ u = y₁) ∨ (w = b₂ ∧ u = x₁))))
    (hcase : (a, b, P, P') = (a₁, b₁, P₁, P₂) ∨ (a, b, P, P') = (b₁, a₁, P₁, P₂) ∨
      (a, b, P, P') = (a₂, b₂, P₂, P₁) ∨ (a, b, P, P') = (b₂, a₂, P₂, P₁))
    (hR : IsPathFrom Gx R r₁ r₂) (hRF : ∀ z ∈ R, z ∈ F)
    (hcopy₁ : ∀ z ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₁ z ↔ Gx.Adj a z))
    (hcopy₂ : ∀ z ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₂ z ↔ Gx.Adj b z)) : False := by
  have hab₁ := isPathFrom_ends_ne hp₁ l1; have hab₂ := isPathFrom_ends_ne hp₂ l2
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  obtain ⟨hr₁R, hr₂R⟩ := isPathFrom_ends_mem hR
  have hcover : ∀ z ∈ Q₁, Gx.Adj z a ∨ Gx.Adj z b := by
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    · exact adj_or_adj_end_of_knotNonadj hab₁ hxy₁ N11
    · exact fun z hz => (adj_or_adj_end_of_knotNonadj hab₁ hxy₁ N11 z hz).symm
    · exact adj_or_adj_end_of_knotNonadj hab₂ hxy₁ N21
    · exact fun z hz => (adj_or_adj_end_of_knotNonadj hab₂ hxy₁ N21 z hz).symm
  obtain ⟨z, hzQ, hznot⟩ := hanti j Q₀ hQ₀
  have hz := (mQ₁ z).mpr hzQ
  rcases hcover z hz with hza | hzb
  · exact hznot ⟨hVQ₁ z hz, r₁, hRF r₁ hr₁R, ((hcopy₁ z (Or.inl (Or.inr hz))).mpr hza.symm).symm⟩
  · exact hznot ⟨hVQ₁ z hz, r₂, hRF r₂ hr₂R, ((hcopy₂ z (Or.inl (Or.inr hz))).mpr hzb.symm).symm⟩

/-- Outcome 4 of the knot attachment theorem contradicts that no vertex of `F` sees both `P₁` and
`P₂`. -/
private lemma false_of_knot_copy_antipath_end_local {Gx : SimpleGraph V} {P₁ P₂ Q₁ Q₂ Q' : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ x y f : V} {F : Set V}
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
    (key : ∀ f ∈ F, ∀ v ∈ P₁, ∀ z ∈ P₂, Gx.Adj f v → Gx.Adj f z → False) (hfF : f ∈ F)
    (hcase : (x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
      (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁))
    (hcopy : ∀ z ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
      (Gx.Adj f z ↔ Gx.Adj x z)) : False := by
  obtain ⟨ha₁P, hb₁P⟩ := isPathFrom_ends_mem hp₁; obtain ⟨ha₂P, hb₂P⟩ := isPathFrom_ends_mem hp₂
  obtain ⟨hx₁Q, hy₁Q⟩ := isPathFrom_ends_mem hq₁; obtain ⟨hx₂Q, hy₂Q⟩ := isPathFrom_ends_mem hq₂
  have hab₁ := isPathFrom_ends_ne hp₁ l1; have hab₂ := isPathFrom_ends_ne hp₂ l2
  have hxy₁ := isPathFrom_ends_ne hq₁ l3; have hxy₂ := isPathFrom_ends_ne hq₂ l4
  have step : ∀ v ∈ P₁, ∀ z ∈ P₂, Gx.Adj x v → Gx.Adj x z → False := fun v hv z hz hxv hxz =>
    key f hfF v hv z hz ((hcopy v (Or.inl (Or.inl hv))).mpr hxv)
      ((hcopy z (Or.inl (Or.inr hz))).mpr hxz)
  rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h
  · exact step a₁ ha₁P a₂ ha₂P (h.1 ▸ adj_end_of_knotNonadj hab₁ hxy₁ hx₁Q N11)
      (h.1 ▸ adj_end_of_knotNonadj hab₂ hxy₁ hx₁Q N21)
  · exact step b₁ hb₁P b₂ hb₂P
      (h.1 ▸ adj_end_of_knotNonadj hab₁.symm hxy₁.symm hy₁Q (knotNonadj_swap_ends N11))
      (h.1 ▸ adj_end_of_knotNonadj hab₂.symm hxy₁.symm hy₁Q (knotNonadj_swap_ends N21))
  · exact step a₁ ha₁P b₂ hb₂P (h.1 ▸ adj_end_of_knotNonadj hab₁ hxy₂ hx₂Q N12)
      (h.1 ▸ adj_end_of_knotNonadj hab₂.symm hxy₂ hx₂Q (knotNonadj_swap_ends N22))
  · exact step b₁ hb₁P a₂ ha₂P
      (h.1 ▸ adj_end_of_knotNonadj hab₁.symm hxy₂.symm hy₂Q (knotNonadj_swap_ends N12))
      (h.1 ▸ adj_end_of_knotNonadj hab₂ hxy₂.symm hy₂Q N22)

/-- Let `F` satisfy `ConnectedLocalSet` and `SmallerSubsetsLocal` under
`MaximalStriationHypotheses`, with attachments that are not local. Suppose the attachments of `F`
meet at most one strip and contain no whole antirung. Then the attachments of `F` on strips are
complete to its attachments on antistrips. -/
private theorem attachments_on_strips_complete_to_antistrips [Finite V] {Gx : SimpleGraph V}
    {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F)
    (hone : ∀ i i' : Fin m,
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S i')).Nonempty → i = i')
    (hanti : ∀ (j : Fin n) (Q : List V), IsSRung Gxᶜ (T j) Q →
      ∃ v ∈ Q, v ∉ attachments Gx F (striationVertices S T)) :
    Gx.IsCompleteBetween
      (attachments Gx F (striationVertices S T) ∩ (⋃ i : Fin m, stripVertices (S i)))
      (attachments Gx F (striationVertices S T) ∩
        (⋃ j : Fin n, stripVertices (T j))) := by
  classical
  intro u hu w hw
  by_contra huw
  obtain ⟨hberge, hnoenl, hnoover, hnoovercompl, hmax⟩ := id hs
  have hL : IsStriation Gx S T := hmax.1
  obtain ⟨i, huS⟩ := Set.mem_iUnion.mp hu.2
  obtain ⟨j, hwT⟩ := Set.mem_iUnion.mp hw.2
  obtain ⟨P₀, hP₀, huP⟩ := IsStrip.exists_sRung_mem (hL.1 i) huS
  obtain ⟨Q₀, hQ₀, hwQ⟩ := IsStrip.exists_sRung_mem (hL.2.1 j) hwT
  obtain ⟨i', j', hii', hjj', htwist⟩ := exists_twist_through hL i j
  obtain ⟨P₀', hP₀'⟩ := IsStrip.exists_sRung (hL.1 i')
  obtain ⟨Q₀', hQ₀'⟩ := IsStrip.exists_sRung (hL.2.1 j')
  obtain ⟨P₁, P₂, Q₁, Q₂, eP₁, eP₂, eQ₁, eQ₂, hknot⟩ :=
    exists_knot_of_twist hL hii' hjj' htwist hP₀ hP₀' hQ₀ hQ₀'
  have mP₁ := mem_iff_mem_of_eq_or_reverse eP₁; have mP₂ := mem_iff_mem_of_eq_or_reverse eP₂
  have mQ₁ := mem_iff_mem_of_eq_or_reverse eQ₁; have mQ₂ := mem_iff_mem_of_eq_or_reverse eQ₂
  have huP₁ : u ∈ P₁ := (mP₁ u).mpr huP
  have hwQ₁ : w ∈ Q₁ := (mQ₁ w).mpr hwQ
  have hVP₁ : ∀ v ∈ P₁, v ∈ striationVertices S T := fun v hv =>
    Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, mem_stripVertices_of_isSRung hP₀ ((mP₁ v).mp hv)⟩)
  have hVP₂ : ∀ v ∈ P₂, v ∈ striationVertices S T := fun v hv =>
    Set.mem_union_left _
      (Set.mem_iUnion.mpr ⟨i', mem_stripVertices_of_isSRung hP₀' ((mP₂ v).mp hv)⟩)
  have hVQ₁ : ∀ v ∈ Q₁, v ∈ striationVertices S T := fun v hv =>
    Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, mem_stripVertices_of_isSRung hQ₀ ((mQ₁ v).mp hv)⟩)
  let K : Set V := {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}
  have hFK : F ⊆ Kᶜ := fun f hf hfK => hF.1 hf (by
    rcases hfK with ((hv | hv) | hv) | hv
    · exact hVP₁ f hv
    · exact hVP₂ f hv
    · exact hVQ₁ f hv
    · exact Set.mem_union_right _
        (Set.mem_iUnion.mpr ⟨j', mem_stripVertices_of_isSRung hQ₀' ((mQ₂ f).mp hv)⟩))
  have hnl : ¬ LocalForKnot Gx P₁ P₂ Q₁ Q₂ (attachments Gx F K) := fun ⟨_, _, _, hcomplete⟩ =>
    huw (hcomplete ⟨⟨Or.inl (Or.inl (Or.inl huP₁)), hu.1.2⟩, Or.inl huP₁⟩
      ⟨⟨Or.inl (Or.inr hwQ₁), hw.1.2⟩, Or.inl hwQ₁⟩)
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hp₁, hp₂, hq₁, hq₂,
    -, -, -, -, -, -, l1, l2, l3, l4, -, -, -, -, -, -, N11, N12, N21, N22⟩ := id hknot
  have key : ∀ f ∈ F, ∀ v ∈ P₁, ∀ z ∈ P₂, Gx.Adj f v → Gx.Adj f z → False :=
    fun f hf v hv z hz hfv hfz => hii' ((hF.2.2 f hf).1 i i'
      ⟨v, ⟨hfv, hVP₁ v hv⟩, mem_stripVertices_of_isSRung hP₀ ((mP₁ v).mp hv)⟩
      ⟨z, ⟨hfz, hVP₂ z hz⟩, mem_stripVertices_of_isSRung hP₀' ((mP₂ z).mp hz)⟩)
  rcases attachment_outcomes_of_nonlocal_knot Gx hberge P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hp₁ hp₂ hq₁ hq₂ K rfl hnoenl hnoover hnoovercompl
      F hFK hF.2.1 hnl with h1 | h2 | h3 | h4
  · obtain ⟨f, hfF, -, ⟨v, ⟨hfv, -⟩, hvP⟩, ⟨z, ⟨hfz, -⟩, hzP⟩, -⟩ := h1
    exact key f hfF v hvP z hzP hfv hfz
  · exact false_of_knotOneEndCopyOutcome hs hF hmin hone hanti hP₀ hQ₀ hu.1 hw.1 huP hwQ huw
  · obtain ⟨a, b, P, P', hcase, R, r₁, r₂, hR, hRF, -, hcopy₁, hcopy₂, -, -⟩ := h3
    exact false_of_knot_both_ends_copy_local hQ₀ mQ₁ hVQ₁ hanti hp₁ hp₂ hq₁ l1 l2 l3 N11 N21
      hcase hR hRF hcopy₁ hcopy₂
  · obtain ⟨x, y, Q', hcase, f, hfF, hcopy, -⟩ := h4
    exact false_of_knot_copy_antipath_end_local hp₁ hp₂ hq₁ hq₂ l1 l2 l3 l4 N11 N12 N21 N22
      key hfF hcase hcopy

/-! ### The minimal counterexample cannot exist -/

/-- Under `MaximalStriationHypotheses`, if `F` satisfies `ConnectedLocalSet` and
`SmallerSubsetsLocal`, then the attachments of `F` to the striation are local. -/
theorem localForStriation_of_smallerSubsetsLocal [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hs : MaximalStriationHypotheses Gx S T) (hF : ConnectedLocalSet Gx S T F) (hmin :
        SmallerSubsetsLocal Gx S T F) :
    LocalForStriation Gx S T (attachments Gx F (striationVertices S T)) := by
  classical
  by_contra hnot
  exact hnot
    ⟨fun i i' hi hi' => eq_of_attachments_meet_strips hs hF hmin i i' hi hi',
      fun j Q hQ => exists_not_attachment_of_antirung hs hF hmin j Q hQ,
      attachments_on_strips_complete_to_antistrips hs hF hmin (fun i i' hi hi' =>
          eq_of_attachments_meet_strips hs hF hmin i i' hi hi')
        (fun j Q hQ => exists_not_attachment_of_antirung hs hF hmin j Q hQ)⟩

end PaperLib.PerfectGraph
