/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.StripParts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentTheorem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.Vertex.TwistThroughStrip
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# One knot for a set with a strip attachment

Let `F` be a connected set off a striation, as in the previous file, whose attachments meet only the
strip `Sᵢ`. Let `P₀` be a rung of `Sᵢ` from `a` to `b` with a vertex that has a neighbour in `F`.
Let `Q` be an antirung of `Tⱼ` all of whose vertices have a neighbour in `F`, and let `Q'` be an
antirung of another antistrip. A twist through `Sᵢ` and these two antistrips gives a knot with `P₀`,
a rung of another strip, `Q` and `Q'`. The attachments of `F` to this knot are not local, so the
attachment theorem for knots applies. Its first, second and fourth outcomes would give attachments
on two strips, or a vertex of `Q` with no neighbour in `F`. So the third outcome holds, and by
minimality its odd path uses all of `F`.

## Main results

* `false_of_knot_copy_antipath_end`: no vertex of `F` copies an antipath end
* `oddPath_copying_rung_ends_on_two_antirungs`: the path copies the ends of `P₀` on two antirungs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Orient an odd path `R` so that its ends match `(a, b)` in the requested order. -/
private theorem orient_copying_path {Gx : SimpleGraph V} {F : Set V} {Q Q' R : List V}
    {a b c d r s : V} (hR : IsPathFrom Gx R r s) (hodd : Odd (pathLength R))
    (hset : {z : V | z ∈ R} = F)
    (hc : ∀ z ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj r z ↔ Gx.Adj c z))
    (hd : ∀ z ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj s z ↔ Gx.Adj d z))
    (hint : Gx.IsAntiCompleteBetween {v : V | v ∈ interior R}
      ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'}))
    (hord : (c = a ∧ d = b) ∨ (c = b ∧ d = a)) :
    ∃ (R₀ : List V) (r₀ s₀ : V), IsPathFrom Gx R₀ r₀ s₀ ∧ Odd (pathLength R₀) ∧
      {v : V | v ∈ R₀} = F ∧
      (∀ w ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj r₀ w ↔ Gx.Adj a w)) ∧
      (∀ w ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj s₀ w ↔ Gx.Adj b w)) ∧
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R₀}
        ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'}) := by
  rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨R, r, s, hR, hodd, hset, hc, hd, hint⟩
  · refine ⟨R.reverse, s, r, isPathFrom_reverse hR, ?_, ?_, hd, hc, ?_⟩
    · rwa [pathLength_reverse]
    · rw [← hset]; ext z; exact List.mem_reverse
    · intro z hz
      exact hint (mem_interior_reverse.mp hz)

/-- A minimal nonlocal set `F` covering `Q` cannot realise the one-end-copy knot outcome. -/
private theorem false_of_one_end_copy_on_knot {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hminEq : ∀ F' : Set V, F' ⊆ F → ConnectedSet Gx F' →
      ¬ LocalForStriation Gx S T (attachments Gx F' (striationVertices S T)) → F' = F)
    {j : Fin n} {Q Q₁ Q₂ P P' R : List V} {c d e r₁ r₂ : V}
    (hVQ₁ : ∀ v ∈ Q₁, v ∈ stripVertices (T j))
    (mQ₁ : ∀ v : V, v ∈ Q₁ ↔ v ∈ Q)
    (hQall : ∀ v ∈ Q, ∃ f ∈ F, Gx.Adj v f)
    (hcQ : c ∈ Q₁) (hdQ : d ∈ Q₁) (hec : Gx.Adj e c) (hned : ¬ Gx.Adj e d)
    (honly : ∀ z ∈ P, z ≠ e → ¬ Gx.Adj z c)
    (hPS : ∀ z ∈ P, z ∈ ⋃ k : Fin m, stripVertices (S k))
    (hR : IsPathFrom Gx R r₁ r₂) (hRF : ∀ z ∈ R, z ∈ F)
    (hcopy : ∀ z ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₁ z ↔ Gx.Adj e z))
    (hantic : Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
      ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}))
    (hwit : ∃ z ∈ ({v : V | v ∈ P} \ {e} : Set V), Gx.Adj r₂ z) : False := by
  obtain ⟨w, ⟨hwP, hwe⟩, hr₂w⟩ := hwit
  obtain ⟨hr₁R, hr₂R⟩ := isPathFrom_ends_mem hR
  have hRcand : ConnectedSet Gx {z : V | z ∈ R} :=
    connectedSet_setOf_mem_of_isPathList hR.1
  have hLQ₁ : c ∈ striationVertices S T :=
    Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, hVQ₁ c hcQ⟩)
  have hcatt : c ∈ attachments Gx {z : V | z ∈ R} (striationVertices S T) :=
    ⟨hLQ₁, r₁, hr₁R, ((hcopy c (Or.inl (Or.inr hcQ))).mpr hec).symm⟩
  have hwatt : w ∈ attachments Gx {z : V | z ∈ R} (striationVertices S T) :=
    ⟨Set.mem_union_left _ (hPS w hwP), r₂, hr₂R, hr₂w.symm⟩
  have heq : {z : V | z ∈ R} = F := by
    refine hminEq _ hRF hRcand ?_
    rintro ⟨-, -, hcomplete⟩
    exact honly w hwP hwe
      (hcomplete ⟨hwatt, hPS w hwP⟩ ⟨hcatt, Set.mem_iUnion.mpr ⟨j, hVQ₁ c hcQ⟩⟩)
  obtain ⟨f, hfF, hdf⟩ := hQall d ((mQ₁ d).mp hdQ)
  have hfR : f ∈ R := by
    have : f ∈ {z : V | z ∈ R} := by rw [heq]; exact hfF
    exact this
  have hfr₁ : f = r₁ := by
    by_contra hne
    exact hantic ⟨hfR, hne⟩ (Or.inl (Or.inr hdQ)) hdf.symm
  exact hned ((hcopy d (Or.inl (Or.inr hdQ))).mp (hfr₁ ▸ hdf.symm))

/-- Outcome 3 of the knot attachment theorem either produces the desired odd path copying `(a, b)`
on `Q ∪ Q'` or contradicts that `u ∈ P₁` has a neighbour in `F`. -/
private lemma oddPath_of_knot_both_ends_copy {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hminEq : ∀ F' : Set V, F' ⊆ F → ConnectedSet Gx F' →
      ¬ LocalForStriation Gx S T (attachments Gx F' (striationVertices S T)) → F' = F)
    {j : Fin n} {P₀ Q Q' P₁ P₂ Q₁ Q₂ R : List V} {a b u a₁ b₁ a₂ b₂ x₁ y₁ c d r₁ r₂ : V}
    {P P' : List V}
    (hQ : IsSRung Gxᶜ (T j) Q) (huP : u ∈ P₀) (huX : ∃ f ∈ F, Gx.Adj u f)
    (mP₁ : ∀ v, v ∈ P₁ ↔ v ∈ P₀) (mQ₁ : ∀ v, v ∈ Q₁ ↔ v ∈ Q) (mQ₂ : ∀ v, v ∈ Q₂ ↔ v ∈ Q')
    (hLQ₁ : ∀ v ∈ Q₁, v ∈ striationVertices S T)
    (hp₁ : IsPathFrom Gx P₁ a₁ b₁) (hp₂ : IsPathFrom Gx P₂ a₂ b₂) (hq₁ : IsPathFrom Gxᶜ Q₁ x₁ y₁)
    (l1 : 1 ≤ pathLength P₁) (l2 : 1 ≤ pathLength P₂) (l3 : 1 ≤ pathLength Q₁)
    (hantiP : Gx.IsAntiCompleteBetween {v : V | v ∈ P₁} {v : V | v ∈ P₂})
    (N11 : ∀ u ∈ Q₁, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₁ ∧ u = y₁) ∨ (w = b₁ ∧ u = x₁))))
    (N21 : ∀ u ∈ Q₁, ∀ w ∈ ({a₂, b₂} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₂ ∧ u = y₁) ∨ (w = b₂ ∧ u = x₁))))
    (hends : (a₁ = a ∧ b₁ = b) ∨ (a₁ = b ∧ b₁ = a))
    (hcase : (c, d, P, P') = (a₁, b₁, P₁, P₂) ∨ (c, d, P, P') = (b₁, a₁, P₁, P₂) ∨
      (c, d, P, P') = (a₂, b₂, P₂, P₁) ∨ (c, d, P, P') = (b₂, a₂, P₂, P₁))
    (hR : IsPathFrom Gx R r₁ r₂) (hRF : ∀ v ∈ R, v ∈ F) (hodd : Odd (pathLength R))
    (hcopy₁ : ∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₁ w ↔ Gx.Adj c w))
    (hcopy₂ : ∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₂ w ↔ Gx.Adj d w))
    (hantiI : Gx.IsAntiCompleteBetween {v : V | v ∈ interior R}
      ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂})) :
    ∃ (R' : List V) (r s : V), IsPathFrom Gx R' r s ∧ Odd (pathLength R') ∧
      {v : V | v ∈ R'} = F ∧
      (∀ w ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj r w ↔ Gx.Adj a w)) ∧
      (∀ w ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj s w ↔ Gx.Adj b w)) ∧
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R'}
        ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'}) := by
  have hab₁ := isPathFrom_ends_ne hp₁ l1
  have hab₂ := isPathFrom_ends_ne hp₂ l2
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  obtain ⟨ha₂P, hb₂P⟩ := isPathFrom_ends_mem hp₂
  obtain ⟨hr₁R, hr₂R⟩ := isPathFrom_ends_mem hR
  have hcover : ∀ z ∈ Q₁, Gx.Adj z c ∨ Gx.Adj z d := by
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    · exact adj_or_adj_end_of_knotNonadj hab₁ hxy₁ N11
    · exact adj_or_adj_end_of_knotNonadj hab₁.symm hxy₁.symm (knotNonadj_swap_ends N11)
    · exact adj_or_adj_end_of_knotNonadj hab₂ hxy₁ N21
    · exact adj_or_adj_end_of_knotNonadj hab₂.symm hxy₁.symm (knotNonadj_swap_ends N21)
  have memQQ : ∀ (Pz : List V) (z : V), z ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V) →
      z ∈ ({v : V | v ∈ Pz} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V) := by
    rintro Pz z (hz | hz)
    · exact Or.inl (Or.inr ((mQ₁ z).mpr hz))
    · exact Or.inr ((mQ₂ z).mpr hz)
  have hRsetF : {z : V | z ∈ R} = F := by
    refine hminEq _ hRF (connectedSet_setOf_mem_of_isPathList hR.isPathList) ?_
    intro hloc
    obtain ⟨z, hzQ, hznot⟩ := hloc.2.1 j Q hQ
    refine hznot ⟨hLQ₁ z ((mQ₁ z).mpr hzQ), ?_⟩
    rcases hcover z ((mQ₁ z).mpr hzQ) with hadj | hadj
    · exact ⟨r₁, hr₁R, ((hcopy₁ z (Or.inl (Or.inr ((mQ₁ z).mpr hzQ)))).mpr hadj.symm).symm⟩
    · exact ⟨r₂, hr₂R, ((hcopy₂ z (Or.inl (Or.inr ((mQ₁ z).mpr hzQ)))).mpr hadj.symm).symm⟩
  have hcontraP₂ : P' = P₁ → c ∈ P₂ → d ∈ P₂ → False := by
    intro e4 hcP₂ hdP₂
    rw [e4] at hcopy₁ hcopy₂ hantiI
    obtain ⟨f, hfF, huf⟩ := huX
    have hfR : f ∈ R := hRsetF.symm.subset hfF
    have huP₁ : u ∈ P₁ := (mP₁ u).mpr huP
    by_cases hf1 : f = r₁
    · subst f; exact hantiP huP₁ hcP₂ ((hcopy₁ u (Or.inl (Or.inl huP₁))).mp huf.symm).symm
    · by_cases hf2 : f = r₂
      · subst f; exact hantiP huP₁ hdP₂ ((hcopy₂ u (Or.inl (Or.inl huP₁))).mp huf.symm).symm
      · exact hantiI ((mem_interior_iff_of_pathFrom hR).mpr ⟨hfR, hf1, hf2⟩)
          (Or.inl (Or.inl huP₁)) huf.symm
  rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨e1, e2, -, e4⟩ := h
  · refine orient_copying_path hR hodd hRsetF (fun z hz => hcopy₁ z (memQQ P' z hz))
      (fun z hz => hcopy₂ z (memQQ P' z hz)) (fun z hz w hw => hantiI hz (memQQ P' w hw)) ?_
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨e1.trans h1, e2.trans h2⟩
    · exact Or.inr ⟨e1.trans h1, e2.trans h2⟩
  · refine orient_copying_path hR hodd hRsetF (fun z hz => hcopy₁ z (memQQ P' z hz))
      (fun z hz => hcopy₂ z (memQQ P' z hz)) (fun z hz w hw => hantiI hz (memQQ P' w hw)) ?_
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨e1.trans h2, e2.trans h1⟩
    · exact Or.inl ⟨e1.trans h2, e2.trans h1⟩
  · exact (hcontraP₂ e4 (e1 ▸ ha₂P) (e2 ▸ hb₂P)).elim
  · exact (hcontraP₂ e4 (e1 ▸ hb₂P) (e2 ▸ ha₂P)).elim

/-- If no vertex of `F` sees both `P₁` and `P₂`, then no vertex of `F` can copy an antipath end of
the knot on `P₁ ∪ P₂`. -/
theorem false_of_knot_copy_antipath_end {Gx : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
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

/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a striation. Let `F` be a connected
set off the striation such that every connected subset of `F` whose attachments are not local equals
`F`, and suppose the attachments of `F` meet at most one strip. Let `P₀` be a rung of `Sᵢ` from `a`
to `b` with a vertex that has a neighbour in `F`. Let `Q` be an antirung of `Tⱼ` all of whose
vertices have a neighbour in `F`, and let `Q'` be an antirung of `Tⱼ'` with `j ≠ j'`. Then `F` is
the vertex set of an odd path from `r` to `s` such that, in `Q ∪ Q'`, the vertex `r` has the same
neighbours as `a`, the vertex `s` has the same neighbours as `b`, and the interior of the path has
no neighbours. -/
theorem oddPath_copying_rung_ends_on_two_antirungs [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx)
    (hnoenl : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gx J' ∨ Appears Gxᶜ J'))
    (hnoover : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gx.induce K'),
      IsAppearance Gx (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gx H K' φ)
    (hnoovercompl : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gxᶜ.induce K'),
      IsAppearance Gxᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gxᶜ H K' φ)
    (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ) (hFconn : ConnectedSet Gx F)
    (hminEq : ∀ F' : Set V, F' ⊆ F → ConnectedSet Gx F' →
      ¬ LocalForStriation Gx S T (attachments Gx F' (striationVertices S T)) → F' = F)
    (hone : ∀ k k' : Fin m,
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S k)).Nonempty →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S k')).Nonempty → k = k')
    {i : Fin m} {j j' : Fin n} (hjj' : j ≠ j')
    {P₀ Q Q' : List V} {a b u : V}
    (hP₀ : IsSRung Gx (S i) P₀) (hP₀ab : IsPathFrom Gx P₀ a b)
    (huP : u ∈ P₀) (huX : ∃ f ∈ F, Gx.Adj u f)
    (hQ : IsSRung Gxᶜ (T j) Q) (hQ' : IsSRung Gxᶜ (T j') Q')
    (hQall : ∀ v ∈ Q, ∃ f ∈ F, Gx.Adj v f) :
    ∃ (R : List V) (r s : V), IsPathFrom Gx R r s ∧ Odd (pathLength R) ∧
      {v : V | v ∈ R} = F ∧
      (∀ w ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj r w ↔ Gx.Adj a w)) ∧
      (∀ w ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj s w ↔ Gx.Adj b w)) ∧
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R}
        ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'}) := by
  classical
  obtain ⟨i', hii', htw⟩ := exists_twist_with_fixed_strip hL i hjj'
  obtain ⟨P₀', hP₀'⟩ := IsStrip.exists_sRung (hL.1 i')
  obtain ⟨P₁, P₂, Q₁, Q₂, eP₁, eP₂, eQ₁, eQ₂, hknot⟩ :=
    exists_knot_of_twist hL hii' hjj' htw hP₀ hP₀' hQ hQ'
  have mP₁ := mem_iff_mem_of_eq_or_reverse eP₁; have mP₂ := mem_iff_mem_of_eq_or_reverse eP₂
  have mQ₁ := mem_iff_mem_of_eq_or_reverse eQ₁; have mQ₂ := mem_iff_mem_of_eq_or_reverse eQ₂
  have hVP₁ : ∀ v ∈ P₁, v ∈ stripVertices (S i) :=
    fun v hv => mem_stripVertices_of_isSRung hP₀ ((mP₁ v).mp hv)
  have hVP₂ : ∀ v ∈ P₂, v ∈ stripVertices (S i') :=
    fun v hv => mem_stripVertices_of_isSRung hP₀' ((mP₂ v).mp hv)
  have hVQ₁ : ∀ v ∈ Q₁, v ∈ stripVertices (T j) :=
    fun v hv => mem_stripVertices_of_isSRung hQ ((mQ₁ v).mp hv)
  have hLQ₁ : ∀ v ∈ Q₁, v ∈ striationVertices S T :=
    fun v hv => Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, hVQ₁ v hv⟩)
  have attS : ∀ (k : Fin m) (v : V), v ∈ stripVertices (S k) → (∃ f ∈ F, Gx.Adj v f) →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S k)).Nonempty :=
    fun k v hv ⟨f, hf, hadj⟩ =>
      ⟨v, ⟨Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨k, hv⟩), f, hf, hadj⟩, hv⟩
  have key2 : ∀ v ∈ P₁, ∀ w ∈ P₂, (∃ f ∈ F, Gx.Adj v f) → (∃ f ∈ F, Gx.Adj w f) → False :=
    fun v hv w hw h1 h2 => hii' (hone i i' (attS i v (hVP₁ v hv) h1) (attS i' w (hVP₂ w hw) h2))
  let K : Set V := {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}
  have hFK : F ⊆ Kᶜ := fun f hf hfK => hFsub hf (by
    rcases hfK with ((hv | hv) | hv) | hv
    · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hVP₁ f hv⟩)
    · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i', hVP₂ f hv⟩)
    · exact hLQ₁ f hv
    · exact Set.mem_union_right _
        (Set.mem_iUnion.mpr ⟨j', mem_stripVertices_of_isSRung hQ' ((mQ₂ f).mp hv)⟩))
  have hnl : ¬ LocalForKnot Gx P₁ P₂ Q₁ Q₂ (attachments Gx F K) := fun ⟨_, hnQ₁, _, _⟩ =>
    hnQ₁ (fun v hv => ⟨Or.inl (Or.inr hv), hQall v ((mQ₁ v).mp hv)⟩)
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hp₁, hp₂, hq₁, hq₂,
    -, -, -, -, -, -, l1, l2, l3, l4, hantiP, -, E11, -, E21, -, N11, N12, N21, N22⟩ := id hknot
  obtain ⟨hx₁Q, hy₁Q⟩ := isPathFrom_ends_mem hq₁
  have hab₁ := isPathFrom_ends_ne hp₁ l1; have hab₂ := isPathFrom_ends_ne hp₂ l2
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  have hends : (a₁ = a ∧ b₁ = b) ∨ (a₁ = b ∧ b₁ = a) := by
    rcases eP₁ with rfl | rfl
    · exact Or.inl (end_eq_of_same_path hp₁ hP₀ab)
    · exact Or.inr (end_eq_of_same_path hp₁ (isPathFrom_reverse hP₀ab))
  rcases attachment_outcomes_of_nonlocal_knot Gx hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hp₁ hp₂ hq₁ hq₂ K rfl hnoenl hnoover
      hnoovercompl F hFK hFconn hnl with h1 | h2 | h3 | h4
  · obtain ⟨f, hfF, -, ⟨v, ⟨hfv, -⟩, hvP⟩, ⟨w, ⟨hfw, -⟩, hwP⟩, -⟩ := h1
    exact (key2 v hvP w hwP ⟨f, hfF, hfv.symm⟩ ⟨f, hfF, hfw.symm⟩).elim
  · exfalso
    obtain ⟨e, P, P', hcase, R, r₁, r₂, hR, hRF, hcopy, hantic, hwit, -⟩ := h2
    have hPS₁ : ∀ z ∈ P₁, z ∈ ⋃ k : Fin m, stripVertices (S k) :=
      fun z hz => Set.mem_iUnion.mpr ⟨i, hVP₁ z hz⟩
    have hPS₂ : ∀ z ∈ P₂, z ∈ ⋃ k : Fin m, stripVertices (S k) :=
      fun z hz => Set.mem_iUnion.mpr ⟨i', hVP₂ z hz⟩
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h
    · exact false_of_one_end_copy_on_knot hminEq hVQ₁ mQ₁ hQall hx₁Q hy₁Q
        (adj_end_of_knotNonadj hab₁ hxy₁ hx₁Q N11).symm
        (fun hadj => ((N11 y₁ hy₁Q e (Set.mem_insert _ _)).mpr (Or.inl ⟨rfl, rfl⟩)) hadj.symm)
        (not_adj_of_knotEdges hxy₁ E11) hPS₁ hR hRF hcopy hantic hwit
    · exact false_of_one_end_copy_on_knot hminEq hVQ₁ mQ₁ hQall hy₁Q hx₁Q
        (adj_end_of_knotNonadj hab₁.symm hxy₁.symm hy₁Q (knotNonadj_swap_ends N11)).symm
        (fun hadj => ((N11 x₁ hx₁Q e (Set.mem_insert_of_mem _ rfl)).mpr
          (Or.inr ⟨rfl, rfl⟩)) hadj.symm)
        (not_adj_of_knotEdges hxy₁.symm (knotEdges_swap E11)) hPS₁ hR hRF hcopy hantic hwit
    · exact false_of_one_end_copy_on_knot hminEq hVQ₁ mQ₁ hQall hx₁Q hy₁Q
        (adj_end_of_knotNonadj hab₂ hxy₁ hx₁Q N21).symm
        (fun hadj => ((N21 y₁ hy₁Q e (Set.mem_insert _ _)).mpr (Or.inl ⟨rfl, rfl⟩)) hadj.symm)
        (not_adj_of_knotEdges hxy₁ E21) hPS₂ hR hRF hcopy hantic hwit
    · exact false_of_one_end_copy_on_knot hminEq hVQ₁ mQ₁ hQall hy₁Q hx₁Q
        (adj_end_of_knotNonadj hab₂.symm hxy₁.symm hy₁Q (knotNonadj_swap_ends N21)).symm
        (fun hadj => ((N21 x₁ hx₁Q e (Set.mem_insert_of_mem _ rfl)).mpr
          (Or.inr ⟨rfl, rfl⟩)) hadj.symm)
        (not_adj_of_knotEdges hxy₁.symm (knotEdges_swap E21)) hPS₂ hR hRF hcopy hantic hwit
  · obtain ⟨c, d, P, P', hcase, R, r₁, r₂, hR, hRF, hodd, hcopy₁, hcopy₂, hantiI, -⟩ := h3
    exact oddPath_of_knot_both_ends_copy hminEq hQ huP huX mP₁ mQ₁ mQ₂ hLQ₁ hp₁ hp₂ hq₁
      l1 l2 l3 hantiP N11 N21 hends hcase hR hRF hodd hcopy₁ hcopy₂ hantiI
  · obtain ⟨x, y, Qo, hcase, f, hfF, hcopy, -⟩ := h4
    exact (false_of_knot_copy_antipath_end hp₁ hp₂ hq₁ hq₂ l1 l2 l3 l4 N11 N12 N21 N22
      (fun e he v hv w hw hev hew => key2 v hv w hw ⟨e, he, hev.symm⟩ ⟨e, he, hew.symm⟩)
      hfF hcase hcopy).elim

end PaperLib.PerfectGraph
