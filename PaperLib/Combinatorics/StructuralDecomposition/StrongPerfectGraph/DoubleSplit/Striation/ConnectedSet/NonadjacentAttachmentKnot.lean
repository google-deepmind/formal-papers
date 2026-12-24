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
# One knot for nonadjacent attachments

Let `F` be a connected set off a striation, as in the previous file, whose attachments meet only the
strip `Sᵢ` and contain no whole antirung. Let `P₀` be a rung of `Sᵢ` from `a` to `b`, and let `Q`
and `Q'` be antirungs of two different antistrips, where `u ∈ P₀` and `w ∈ Q` are nonadjacent
attachments. A twist gives a knot with `P₀`, a rung of another strip, `Q` and `Q'`, and the
nonadjacent pair makes the attachments nonlocal. In the attachment theorem for knots, the first and
fourth outcomes would give attachments on two strips, and the third would put a whole antirung
inside the attachments. So the second outcome holds for `P₀`, and by minimality its path uses all of
`F`.

## Main results

* `path_copying_rung_end_on_two_antirungs`: the path copies one end of `P₀` on two antirungs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Outcome 2 of the knot attachment theorem yields the desired path on `F` copying one end of
`P₀` on `Q ∪ Q'`. -/
private lemma path_of_knot_one_end_copy {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hminEq : ∀ F' : Set V, F' ⊆ F → ConnectedSet Gx F' →
      ¬ LocalForStriation Gx S T (attachments Gx F' (striationVertices S T)) → F' = F)
    {i : Fin m} {j : Fin n} {P₀ Q Q' P₁ P₂ Q₁ Q₂ P P' R : List V}
    {a b a₁ b₁ a₂ b₂ x₁ y₁ e r₁ r₂ : V}
    (mP₁ : ∀ v, v ∈ P₁ ↔ v ∈ P₀) (mQ₁ : ∀ v, v ∈ Q₁ ↔ v ∈ Q) (mQ₂ : ∀ v, v ∈ Q₂ ↔ v ∈ Q')
    (hVP₁ : ∀ v ∈ P₁, v ∈ stripVertices (S i)) (hVQ₁ : ∀ v ∈ Q₁, v ∈ stripVertices (T j))
    (hnoP₂ : ∀ v ∈ P₂, ¬ ∃ f ∈ F, Gx.Adj v f)
    (hp₁ : IsPathFrom Gx P₁ a₁ b₁) (hq₁ : IsPathFrom Gxᶜ Q₁ x₁ y₁)
    (l1 : 1 ≤ pathLength P₁) (l3 : 1 ≤ pathLength Q₁)
    (E11 : ∀ u ∈ P₁, ∀ w ∈ ({x₁, y₁} : Set V),
      (Gx.Adj u w ↔ ((u = a₁ ∧ w = x₁) ∨ (u = b₁ ∧ w = y₁))))
    (N11 : ∀ u ∈ Q₁, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₁ ∧ u = y₁) ∨ (w = b₁ ∧ u = x₁))))
    (hends : (a₁ = a ∧ b₁ = b) ∨ (a₁ = b ∧ b₁ = a))
    (hcase : (e, P, P') = (a₁, P₁, P₂) ∨ (e, P, P') = (b₁, P₁, P₂) ∨
      (e, P, P') = (a₂, P₂, P₁) ∨ (e, P, P') = (b₂, P₂, P₁))
    (hR : IsPathFrom Gx R r₁ r₂) (hRF : ∀ v ∈ R, v ∈ F)
    (hcopy : ∀ z ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₁ z ↔ Gx.Adj e z))
    (hantic : Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
      ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}))
    (hwit : ∃ z ∈ ({v : V | v ∈ P} \ {e} : Set V), Gx.Adj r₂ z)
    (hantic2 : Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₂}) ({v : V | v ∈ P} \ {e})) :
    ∃ (c : V) (R' : List V) (r s : V), (c = a ∨ c = b) ∧
      IsPathFrom Gx R' r s ∧ {v : V | v ∈ R'} = F ∧
      (∀ z ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj r z ↔ Gx.Adj c z)) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R'} \ {r}) ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'}) ∧
      (∃ z ∈ ({v : V | v ∈ P₀} \ {c} : Set V), Gx.Adj s z) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R'} \ {s}) ({v : V | v ∈ P₀} \ {c}) := by
  obtain ⟨hr₁R, hr₂R⟩ := isPathFrom_ends_mem hR
  obtain ⟨hx₁Q, hy₁Q⟩ := isPathFrom_ends_mem hq₁
  have hab₁ := isPathFrom_ends_ne hp₁ l1
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  have hgood : ∃ c : V, (c = a₁ ∨ c = b₁) ∧
      (∀ z ∈ ({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (Gx.Adj r₁ z ↔ Gx.Adj c z)) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₁})
        ({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}) ∧
      (∃ z ∈ ({v : V | v ∈ P₁} \ {c} : Set V), Gx.Adj r₂ z) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r₂}) ({v : V | v ∈ P₁} \ {c}) := by
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h
    · exact ⟨e, Or.inl rfl, hcopy, hantic, hwit, hantic2⟩
    · exact ⟨e, Or.inr rfl, hcopy, hantic, hwit, hantic2⟩
    · obtain ⟨zz, ⟨hzz, -⟩, hadj⟩ := hwit
      exact (hnoP₂ zz hzz ⟨r₂, hRF r₂ hr₂R, hadj.symm⟩).elim
    · obtain ⟨zz, ⟨hzz, -⟩, hadj⟩ := hwit
      exact (hnoP₂ zz hzz ⟨r₂, hRF r₂ hr₂R, hadj.symm⟩).elim
  obtain ⟨c, hcab, hcopy, hantic, ⟨p, ⟨hpP₁, hpc⟩, hr₂p⟩, hantic2⟩ := hgood
  obtain ⟨z, hzQ₁, hcz, honly⟩ : ∃ z ∈ Q₁, Gx.Adj c z ∧ ∀ v ∈ P₁, v ≠ c → ¬ Gx.Adj v z := by
    rcases hcab with rfl | rfl
    · exact ⟨x₁, hx₁Q, (adj_end_of_knotNonadj hab₁ hxy₁ hx₁Q N11).symm,
        not_adj_of_knotEdges hxy₁ E11⟩
    · exact ⟨y₁, hy₁Q, (adj_end_of_knotNonadj hab₁.symm hxy₁.symm hy₁Q
        (knotNonadj_swap_ends N11)).symm, not_adj_of_knotEdges hxy₁.symm (knotEdges_swap E11)⟩
  have hRsetF : {v : V | v ∈ R} = F := by
    refine hminEq _ hRF (connectedSet_setOf_mem_of_isPathList hR.isPathList) ?_
    rintro ⟨-, -, hcomplete⟩
    have hzatt : z ∈ attachments Gx {v : V | v ∈ R} (striationVertices S T) :=
      ⟨Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, hVQ₁ z hzQ₁⟩), r₁, hr₁R,
        ((hcopy z (Or.inl (Or.inr hzQ₁))).mpr hcz).symm⟩
    have hpatt : p ∈ attachments Gx {v : V | v ∈ R} (striationVertices S T) :=
      ⟨Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hVP₁ p hpP₁⟩), r₂, hr₂R, hr₂p.symm⟩
    exact honly p hpP₁ hpc
      (hcomplete ⟨hpatt, Set.mem_iUnion.mpr ⟨i, hVP₁ p hpP₁⟩⟩
        ⟨hzatt, Set.mem_iUnion.mpr ⟨j, hVQ₁ z hzQ₁⟩⟩)
  have hcab' : c = a ∨ c = b := by
    rcases hcab with rfl | rfl <;> rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  refine ⟨c, R, r₁, r₂, hcab', hR, hRsetF, ?_, ?_, ⟨p, ⟨(mP₁ p).mp hpP₁, hpc⟩, hr₂p⟩,
    fun v hv zz hzz => hantic2 hv ⟨(mP₁ zz).mpr hzz.1, hzz.2⟩⟩
  · rintro zz (hzz | hzz)
    · exact hcopy zz (Or.inl (Or.inr ((mQ₁ zz).mpr hzz)))
    · exact hcopy zz (Or.inr ((mQ₂ zz).mpr hzz))
  · rintro v hv zz (hzz | hzz)
    · exact hantic hv (Or.inl (Or.inr ((mQ₁ zz).mpr hzz)))
    · exact hantic hv (Or.inr ((mQ₂ zz).mpr hzz))

/-- Outcome 3 of the knot attachment theorem contradicts that `Q₁` has a vertex with no neighbour
in `F`. -/
private lemma false_of_knot_both_ends_copy {Gx : SimpleGraph V} {P₁ P₂ Q₁ Q₂ P P' R : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ c d r₁ r₂ : V} {F : Set V}
    (hp₁ : IsPathFrom Gx P₁ a₁ b₁) (hp₂ : IsPathFrom Gx P₂ a₂ b₂) (hq₁ : IsPathFrom Gxᶜ Q₁ x₁ y₁)
    (l1 : 1 ≤ pathLength P₁) (l2 : 1 ≤ pathLength P₂) (l3 : 1 ≤ pathLength Q₁)
    (N11 : ∀ u ∈ Q₁, ∀ w ∈ ({a₁, b₁} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₁ ∧ u = y₁) ∨ (w = b₁ ∧ u = x₁))))
    (N21 : ∀ u ∈ Q₁, ∀ w ∈ ({a₂, b₂} : Set V),
      (¬ Gx.Adj u w ↔ ((w = a₂ ∧ u = y₁) ∨ (w = b₂ ∧ u = x₁))))
    (hnQ₁ : ∃ z ∈ Q₁, ¬ ∃ f ∈ F, Gx.Adj z f)
    (hcase : (c, d, P, P') = (a₁, b₁, P₁, P₂) ∨ (c, d, P, P') = (b₁, a₁, P₁, P₂) ∨
      (c, d, P, P') = (a₂, b₂, P₂, P₁) ∨ (c, d, P, P') = (b₂, a₂, P₂, P₁))
    (hR : IsPathFrom Gx R r₁ r₂) (hRF : ∀ v ∈ R, v ∈ F)
    (hcopy₁ : ∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₁ w ↔ Gx.Adj c w))
    (hcopy₂ : ∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (Gx.Adj r₂ w ↔ Gx.Adj d w)) : False := by
  have hab₁ := isPathFrom_ends_ne hp₁ l1
  have hab₂ := isPathFrom_ends_ne hp₂ l2
  have hxy₁ := isPathFrom_ends_ne hq₁ l3
  obtain ⟨hr₁R, hr₂R⟩ := isPathFrom_ends_mem hR
  have hcover : ∀ z ∈ Q₁, Gx.Adj z c ∨ Gx.Adj z d := by
    rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    · exact adj_or_adj_end_of_knotNonadj hab₁ hxy₁ N11
    · exact adj_or_adj_end_of_knotNonadj hab₁.symm hxy₁.symm (knotNonadj_swap_ends N11)
    · exact adj_or_adj_end_of_knotNonadj hab₂ hxy₁ N21
    · exact adj_or_adj_end_of_knotNonadj hab₂.symm hxy₁.symm (knotNonadj_swap_ends N21)
  obtain ⟨zz, hzzQ, hzzn⟩ := hnQ₁
  rcases hcover zz hzzQ with hadj | hadj
  · exact hzzn ⟨r₁, hRF r₁ hr₁R, ((hcopy₁ zz (Or.inl (Or.inr hzzQ))).mpr hadj.symm).symm⟩
  · exact hzzn ⟨r₂, hRF r₂ hr₂R, ((hcopy₂ zz (Or.inl (Or.inr hzzQ))).mpr hadj.symm).symm⟩

/-- Outcome 4 of the knot attachment theorem contradicts that neither `Q₁` nor `Q₂` is covered by
attachments of `F`. -/
private lemma false_of_knot_copy_antipath_end {Gx : SimpleGraph V} {P₁ P₂ Q₁ Q₂ Qo : List V}
    {x₁ y₁ x₂ y₂ x y f : V} {F : Set V}
    (hq₁ : IsPathFrom Gxᶜ Q₁ x₁ y₁) (hq₂ : IsPathFrom Gxᶜ Q₂ x₂ y₂)
    (hcompQ : Gx.IsCompleteBetween {v : V | v ∈ Q₁} {v : V | v ∈ Q₂})
    (hnQ₁ : ∃ z ∈ Q₁, ¬ ∃ f ∈ F, Gx.Adj z f) (hnQ₂ : ∃ z ∈ Q₂, ¬ ∃ f ∈ F, Gx.Adj z f)
    (hfF : f ∈ F)
    (hcase : (x, y, Qo) = (x₁, y₁, Q₂) ∨ (x, y, Qo) = (y₁, x₁, Q₂) ∨
      (x, y, Qo) = (x₂, y₂, Q₁) ∨ (x, y, Qo) = (y₂, x₂, Q₁))
    (hcopy : ∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Qo} : Set V),
      (Gx.Adj f w ↔ Gx.Adj x w)) : False := by
  obtain ⟨hx₁Q, hy₁Q⟩ := isPathFrom_ends_mem hq₁
  obtain ⟨hx₂Q, hy₂Q⟩ := isPathFrom_ends_mem hq₂
  rcases hcase with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h
  · obtain ⟨zz, hzz, hzzn⟩ := hnQ₂
    exact hzzn ⟨f, hfF, ((hcopy zz (Or.inr hzz)).mpr (hcompQ hx₁Q hzz)).symm⟩
  · obtain ⟨zz, hzz, hzzn⟩ := hnQ₂
    exact hzzn ⟨f, hfF, ((hcopy zz (Or.inr hzz)).mpr (hcompQ hy₁Q hzz)).symm⟩
  · obtain ⟨zz, hzz, hzzn⟩ := hnQ₁
    exact hzzn ⟨f, hfF, ((hcopy zz (Or.inr hzz)).mpr (hcompQ hzz hx₂Q).symm).symm⟩
  · obtain ⟨zz, hzz, hzzn⟩ := hnQ₁
    exact hzzn ⟨f, hfF, ((hcopy zz (Or.inr hzz)).mpr (hcompQ hzz hy₂Q).symm).symm⟩

/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a striation. Let `F` be a connected
set off the striation such that every connected subset of `F` whose attachments are not local equals
`F`. Suppose the attachments of `F` meet at most one strip and every antirung has a vertex that is
not an attachment. Let `P₀` be a rung of `Sᵢ` from `a` to `b`, and let `Q` and `Q'` be antirungs of
`Tⱼ` and `Tⱼ'` with `j ≠ j'`. If `u ∈ P₀` and `w ∈ Q` are nonadjacent attachments, then for one end
`c` of `P₀` there is a path `R` from `r` to `s` with vertex set `F` with these properties. In `Q ∪
Q'` the vertex `r` has the same neighbours as `c`, and `R` minus `r` has no neighbours. The vertex
`s` has a neighbour in `P₀` other than `c`, and `R` minus `s` has no neighbour in `P₀` other than
`c`. -/
theorem path_copying_rung_end_on_two_antirungs [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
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
    (hanti : ∀ (k : Fin n) (Qx : List V), IsSRung Gxᶜ (T k) Qx →
      ∃ v ∈ Qx, ¬ ∃ f ∈ F, Gx.Adj v f)
    {i : Fin m} {j j' : Fin n} (hjj' : j ≠ j')
    {P₀ Q Q' : List V} {a b u w : V}
    (hP₀ : IsSRung Gx (S i) P₀) (hP₀ab : IsPathFrom Gx P₀ a b)
    (hQ : IsSRung Gxᶜ (T j) Q) (hQ' : IsSRung Gxᶜ (T j') Q')
    (huP : u ∈ P₀) (huX : ∃ f ∈ F, Gx.Adj u f)
    (hwQ : w ∈ Q) (hwX : ∃ f ∈ F, Gx.Adj w f) (huw : ¬ Gx.Adj u w) :
    ∃ (c : V) (R : List V) (r s : V), (c = a ∨ c = b) ∧
      IsPathFrom Gx R r s ∧ {v : V | v ∈ R} = F ∧
      (∀ z ∈ ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'} : Set V), (Gx.Adj r z ↔ Gx.Adj c z)) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r}) ({v : V | v ∈ Q} ∪ {v : V | v ∈ Q'}) ∧
      (∃ z ∈ ({v : V | v ∈ P₀} \ {c} : Set V), Gx.Adj s z) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {s}) ({v : V | v ∈ P₀} \ {c}) := by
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
  have attS : ∀ (k : Fin m) (v : V), v ∈ stripVertices (S k) → (∃ f ∈ F, Gx.Adj v f) →
      (attachments Gx F (striationVertices S T) ∩ stripVertices (S k)).Nonempty :=
    fun k v hv ⟨f, hf, hadj⟩ =>
      ⟨v, ⟨Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨k, hv⟩), f, hf, hadj⟩, hv⟩
  have hnoP₂ : ∀ v ∈ P₂, ¬ ∃ f ∈ F, Gx.Adj v f := fun v hv hex =>
    hii' (hone i i' (attS i u (hVP₁ u ((mP₁ u).mpr huP)) huX) (attS i' v (hVP₂ v hv) hex))
  have hnQ₁ : ∃ z ∈ Q₁, ¬ ∃ f ∈ F, Gx.Adj z f := by
    obtain ⟨z, hz, hzn⟩ := hanti j Q hQ; exact ⟨z, (mQ₁ z).mpr hz, hzn⟩
  have hnQ₂ : ∃ z ∈ Q₂, ¬ ∃ f ∈ F, Gx.Adj z f := by
    obtain ⟨z, hz, hzn⟩ := hanti j' Q' hQ'; exact ⟨z, (mQ₂ z).mpr hz, hzn⟩
  let K : Set V := {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}
  have hFK : F ⊆ Kᶜ := fun f hf hfK => hFsub hf (by
    rcases hfK with ((hv | hv) | hv) | hv
    · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hVP₁ f hv⟩)
    · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i', hVP₂ f hv⟩)
    · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, hVQ₁ f hv⟩)
    · exact Set.mem_union_right _
        (Set.mem_iUnion.mpr ⟨j', mem_stripVertices_of_isSRung hQ' ((mQ₂ f).mp hv)⟩))
  have hnl : ¬ LocalForKnot Gx P₁ P₂ Q₁ Q₂ (attachments Gx F K) := fun ⟨_, _, _, hcomplete⟩ =>
    huw (hcomplete ⟨⟨Or.inl (Or.inl (Or.inl ((mP₁ u).mpr huP))), huX⟩, Or.inl ((mP₁ u).mpr huP)⟩
      ⟨⟨Or.inl (Or.inr ((mQ₁ w).mpr hwQ)), hwX⟩, Or.inl ((mQ₁ w).mpr hwQ)⟩)
  obtain ⟨a₁, b₁, a₂, b₂, x₁, y₁, x₂, y₂, hp₁, hp₂, hq₁, hq₂,
    -, -, -, -, -, -, l1, l2, l3, -, -, hcompQ, E11, -, -, -, N11, -, N21, -⟩ := id hknot
  have hends : (a₁ = a ∧ b₁ = b) ∨ (a₁ = b ∧ b₁ = a) := by
    rcases eP₁ with rfl | rfl
    · exact Or.inl (end_eq_of_same_path hp₁ hP₀ab)
    · exact Or.inr (end_eq_of_same_path hp₁ (isPathFrom_reverse hP₀ab))
  rcases attachment_outcomes_of_nonlocal_knot Gx hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hp₁ hp₂ hq₁ hq₂ K rfl hnoenl hnoover
      hnoovercompl F hFK hFconn hnl with h1 | h2 | h3 | h4
  · exfalso
    obtain ⟨f, hfF, hsub | hsub, -⟩ := h1
    · obtain ⟨z, hz, hzn⟩ := hnQ₁; exact hzn ⟨f, hfF, ((hsub hz).1 : Gx.Adj f z).symm⟩
    · obtain ⟨z, hz, hzn⟩ := hnQ₂; exact hzn ⟨f, hfF, ((hsub hz).1 : Gx.Adj f z).symm⟩
  · obtain ⟨e, P, P', hcase, R, r₁, r₂, hR, hRF, hcopy, hantic, hwit, hantic2⟩ := h2
    exact path_of_knot_one_end_copy hminEq mP₁ mQ₁ mQ₂ hVP₁ hVQ₁ hnoP₂ hp₁ hq₁ l1 l3
      E11 N11 hends hcase hR hRF hcopy hantic hwit hantic2
  · obtain ⟨c, d, P, P', hcase, R, r₁, r₂, hR, hRF, -, hcopy₁, hcopy₂, -, -⟩ := h3
    exact (false_of_knot_both_ends_copy hp₁ hp₂ hq₁ l1 l2 l3 N11 N21 hnQ₁ hcase
      hR hRF hcopy₁ hcopy₂).elim
  · obtain ⟨x, y, Qo, hcase, f, hfF, hcopy, -⟩ := h4
    exact (false_of_knot_copy_antipath_end hq₁ hq₂ hcompQ hnQ₁ hnQ₂ hfF hcase hcopy).elim

end PaperLib.PerfectGraph
