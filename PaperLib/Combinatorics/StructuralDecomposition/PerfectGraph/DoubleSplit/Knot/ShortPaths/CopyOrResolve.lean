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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex that copies an end of an antipath

Let `x` be an end of the antipath `Qx` of a knot, let `Q'` be the other antipath, and let `f` be a
vertex of `F` outside the knot with the same neighbours as `x` in `P₁ ∪ P₂ ∪ Q'`. The fourth outcome
of the attachment theorem for knots asks for a nonneighbour of `f` on `Qx` other than `x`. This file
shows that such a nonneighbour exists, or the neighbours of `f` resolve the knot. Indeed, if `f` is
adjacent to every vertex of `Qx` other than `x`, then `f` also sees all of `Q'`, since `x` does, and
its neighbours resolve the knot.

## Main results

* `resolves_or_nonneighbour`: the neighbours resolve the knot, or a nonneighbour exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- **If `f` copies `x` on the two paths and on the far antipath, and in addition is complete
to the near antipath except at `x`, then the neighbour set of `f` in `K` resolves the knot.**

`Qx` is the antipath containing `x` and `Q'` is the other one; `xa` (in `P₁`) and `xb` (in
`P₂`) are the unique neighbours of `x` on the two paths. -/
private theorem resolves_of_complete {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ Qx Q' : List V} {K : Set V}
    (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    {f x xa xb : V}
    (hQ'eq : Q' = Q₁ ∨ Q' = Q₂)
    (hcover : ∀ w : V, (w ∈ Q₁ ∨ w ∈ Q₂) → (w ∈ Qx ∨ w ∈ Q'))
    (hxaP : xa ∈ P₁) (hxbP : xb ∈ P₂)
    (hxP₁ : ∀ u ∈ P₁, (G.Adj u x ↔ u = xa))
    (hxP₂ : ∀ u ∈ P₂, (G.Adj u x ↔ u = xb))
    (hxQ' : ∀ w ∈ Q', G.Adj x w)
    (hsame : ∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
      (G.Adj f w ↔ G.Adj x w))
    (hcompl : ∀ w ∈ Qx, w ≠ x → G.Adj f w)
    (hQxK : ∀ w ∈ Qx, w ∈ K) :
    ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet f ∩ K) := by
  classical
  have hP₁K : ∀ w ∈ P₁, w ∈ K := by rw [hK]; exact fun w hw => Or.inl (Or.inl (Or.inl hw))
  have hP₂K : ∀ w ∈ P₂, w ∈ K := by rw [hK]; exact fun w hw => Or.inl (Or.inl (Or.inr hw))
  have hQ₁K : ∀ w ∈ Q₁, w ∈ K := by rw [hK]; exact fun w hw => Or.inl (Or.inr hw)
  have hQ₂K : ∀ w ∈ Q₂, w ∈ K := by rw [hK]; exact fun w hw => Or.inr hw
  have hQ'K : ∀ w ∈ Q', w ∈ K := by
    rcases hQ'eq with rfl | rfl
    exacts [hQ₁K, hQ₂K]
  -- every vertex of the far antipath is a neighbour of `f` inside `K`
  have hQ'X : ∀ w ∈ Q', w ∈ (G.neighborSet f ∩ K) := by
    intro w hw
    exact ⟨(hsame w (Or.inr hw)).mpr (hxQ' w hw), hQ'K w hw⟩
  -- the two path-neighbours of `x` are neighbours of `f` inside `K`
  have hxaX : xa ∈ (G.neighborSet f ∩ K) := by
    refine ⟨(hsame xa (Or.inl (Or.inl hxaP))).mpr ?_, hP₁K xa hxaP⟩
    exact ((hxP₁ xa hxaP).mpr rfl).symm
  have hxbX : xb ∈ (G.neighborSet f ∩ K) := by
    refine ⟨(hsame xb (Or.inl (Or.inr hxbP))).mpr ?_, hP₂K xb hxbP⟩
    exact ((hxP₂ xb hxbP).mpr rfl).symm
  refine ⟨?_, ⟨xa, hxaX, hxaP⟩, ⟨xb, hxbX, hxbP⟩, ?_⟩
  · rcases hQ'eq with h | h
    · exact Or.inl (fun w hw => hQ'X w (h ▸ hw))
    · exact Or.inr (fun w hw => hQ'X w (h ▸ hw))
  · intro u hu w hw hadj
    rcases hcover w hw with hwx | hwQ'
    · by_cases hwe : w = x
      · subst hwe
        rcases hu with hu | hu
        · exact Or.inl ((hxP₁ u hu).mp hadj ▸ hxaX)
        · exact Or.inl ((hxP₂ u hu).mp hadj ▸ hxbX)
      · exact Or.inr ⟨hcompl w hwx hwe, hQxK w hwx⟩
    · exact Or.inr (hQ'X w hwQ')

omit [DecidableEq V] [Fintype V] in
/-- Let `f ∈ F`, let `x` be an end of the antipath `Qx`, and let `Q'` be the other antipath. If `f`
has the same neighbours as `x` in `P₁ ∪ P₂ ∪ Q'`, then the neighbours in `K` of some vertex of `F`
resolve the knot, or some vertex of `Qx` other than `x` is not adjacent to `f`. -/
theorem resolves_or_nonneighbour [Finite V]
    (G : SimpleGraph V)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (F : Set V) (f : V) (hfF : f ∈ F)
    (x y : V) (Q' Qx : List V)
    (hchoice : ((x, y, Q', Qx) = (x₁, y₁, Q₂, Q₁) ∨ (x, y, Q', Qx) = (y₁, x₁, Q₂, Q₁) ∨
      (x, y, Q', Qx) = (x₂, y₂, Q₁, Q₂) ∨ (x, y, Q', Qx) = (y₂, x₂, Q₁, Q₂)))
    (hsame : ∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
      (G.Adj f w ↔ G.Adj x w)) :
    (∃ g ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet g ∩ K)) ∨
      (∃ w ∈ Qx, w ≠ x ∧ ¬ G.Adj f w) := by
  have := Fintype.ofFinite V
  classical
  by_cases hc : ∀ w ∈ Qx, w ≠ x → G.Adj f w
  · refine Or.inl ⟨f, hfF, ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, hq₁len, hq₂len, -, hcomp,
      hE11, hE12, hE21, hE22, -⟩ := knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
    have hxy₁ : x₁ ≠ y₁ := isPathFrom_ends_ne hQ₁ hq₁len
    have hxy₂ : x₂ ≠ y₂ := isPathFrom_ends_ne hQ₂ hq₂len
    have ha₁P : a₁ ∈ P₁ := (isPathFrom_ends_mem hP₁).1
    have hb₁P : b₁ ∈ P₁ := (isPathFrom_ends_mem hP₁).2
    have ha₂P : a₂ ∈ P₂ := (isPathFrom_ends_mem hP₂).1
    have hb₂P : b₂ ∈ P₂ := (isPathFrom_ends_mem hP₂).2
    have hx₁Q : x₁ ∈ Q₁ := (isPathFrom_ends_mem hQ₁).1
    have hy₁Q : y₁ ∈ Q₁ := (isPathFrom_ends_mem hQ₁).2
    have hx₂Q : x₂ ∈ Q₂ := (isPathFrom_ends_mem hQ₂).1
    have hy₂Q : y₂ ∈ Q₂ := (isPathFrom_ends_mem hQ₂).2
    have hQ₁K : ∀ w ∈ Q₁, w ∈ K := by rw [hK]; exact fun w hw => Or.inl (Or.inr hw)
    have hQ₂K : ∀ w ∈ Q₂, w ∈ K := by rw [hK]; exact fun w hw => Or.inr hw
    have hcov1 : ∀ w : V, (w ∈ Q₁ ∨ w ∈ Q₂) → (w ∈ Q₁ ∨ w ∈ Q₂) := fun _ h => h
    have hcov2 : ∀ w : V, (w ∈ Q₁ ∨ w ∈ Q₂) → (w ∈ Q₂ ∨ w ∈ Q₁) := fun _ h => h.symm
    rcases hchoice with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨e1, -, e3, e4⟩ := h <;> rw [e1] at hsame hc <;> rw [e3] at hsame <;>
      rw [e4] at hc
    · refine resolves_of_complete hK (Or.inr rfl) hcov1 ha₁P ha₂P ?_ ?_
        (fun w hw => hcomp hx₁Q hw) hsame hc hQ₁K
      · intro u hu
        rw [hE11 u hu x₁ (by simp)]
        exact ⟨fun hh => hh.elim (fun t => t.1) (fun t => absurd t.2 hxy₁),
          fun hh => Or.inl ⟨hh, rfl⟩⟩
      · intro u hu
        rw [hE21 u hu x₁ (by simp)]
        exact ⟨fun hh => hh.elim (fun t => t.1) (fun t => absurd t.2 hxy₁),
          fun hh => Or.inl ⟨hh, rfl⟩⟩
    · refine resolves_of_complete hK (Or.inr rfl) hcov1 hb₁P hb₂P ?_ ?_
        (fun w hw => hcomp hy₁Q hw) hsame hc hQ₁K
      · intro u hu
        rw [hE11 u hu y₁ (by simp)]
        exact ⟨fun hh => hh.elim (fun t => absurd t.2.symm hxy₁) (fun t => t.1),
          fun hh => Or.inr ⟨hh, rfl⟩⟩
      · intro u hu
        rw [hE21 u hu y₁ (by simp)]
        exact ⟨fun hh => hh.elim (fun t => absurd t.2.symm hxy₁) (fun t => t.1),
          fun hh => Or.inr ⟨hh, rfl⟩⟩
    · refine resolves_of_complete hK (Or.inl rfl) hcov2 ha₁P hb₂P ?_ ?_
        (fun w hw => (hcomp hw hx₂Q).symm) hsame hc hQ₂K
      · intro u hu
        rw [hE12 u hu x₂ (by simp)]
        exact ⟨fun hh => hh.elim (fun t => t.1) (fun t => absurd t.2 hxy₂),
          fun hh => Or.inl ⟨hh, rfl⟩⟩
      · intro u hu
        rw [hE22 u hu x₂ (by simp)]
        exact ⟨fun hh => hh.elim (fun t => absurd t.2 hxy₂) (fun t => t.1),
          fun hh => Or.inr ⟨hh, rfl⟩⟩
    · refine resolves_of_complete hK (Or.inl rfl) hcov2 hb₁P ha₂P ?_ ?_
        (fun w hw => (hcomp hw hy₂Q).symm) hsame hc hQ₂K
      · intro u hu
        rw [hE12 u hu y₂ (by simp)]
        exact ⟨fun hh => hh.elim (fun t => absurd t.2.symm hxy₂) (fun t => t.1),
          fun hh => Or.inr ⟨hh, rfl⟩⟩
      · intro u hu
        rw [hE22 u hu y₂ (by simp)]
        exact ⟨fun hh => hh.elim (fun t => t.1) (fun t => absurd t.2.symm hxy₂),
          fun hh => Or.inl ⟨hh, rfl⟩⟩
  · push Not at hc
    obtain ⟨w, hw, hwx, hwadj⟩ := hc
    exact Or.inr ⟨w, hw, hwx, hwadj⟩

end PaperLib.PerfectGraph
