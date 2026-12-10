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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.Enlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortAntipaths.LongBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.CopyOrResolve
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.NonmajorDictionary
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A vertex that is not major in the complement

Let a knot have paths of length one, so that in the complement its vertex set `K` carries a
degenerate appearance `L(H)` of `K₄`. Suppose some vertex `f` of `F` is not major for `L(H)` in the
complement. Then the result on paths with nonlocal attachments can be applied in the complement to
the set `{f}`. This file turns its outcome into one of the outcomes of the attachment theorem for
knots. A path between cliques on no common branch gives a `K₄`-enlargement in the complement, which
is excluded. A pattern on a one-edge branch, carried by an end `a₁` say of a path of the knot, makes
`f` have the same neighbours as `a₁` in the rest of `K`, which gives the second outcome. A pattern
on a long branch, carried by an antipath, makes `f` have the same neighbours as an end `x₁` say of
it in `P₁ ∪ P₂ ∪ Q₂`. Then the neighbours of `f` resolve the knot, or the fourth outcome holds.

## Main results

* `knotAttachmentOutcome_of_nonmajor_compl`: the outcome for a vertex that is not major

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Two outcome shapes for a one-vertex path -/

omit [Fintype V] [DecidableEq V] in
/-- Package a single vertex `f ∈ F` copying a path end `a` into the second attachment outcome. -/
private theorem conclusion_two {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K F : Set V} {f : V} (hfF : f ∈ F)
    {a a' : V} {P P' : List V}
    (hchoice : ((a, P, P') = (a₁, P₁, P₂) ∨ (a, P, P') = (b₁, P₁, P₂) ∨
      (a, P, P') = (a₂, P₂, P₁) ∨ (a, P, P') = (b₂, P₂, P₁)))
    (hsame : ∀ w ∈ ({v : V | v ∈ P'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      (G.Adj f w ↔ G.Adj a w))
    (ha'P : a' ∈ P) (ha'a : a' ≠ a) (hadj : G.Adj f a') :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  refine Or.inr (Or.inl ⟨a, P, P', hchoice, [f], f, f,
    ⟨isPathList_singleton G f, rfl, rfl⟩, ?_, hsame, ?_,
    ⟨a', ⟨ha'P, ha'a⟩, hadj⟩, ?_⟩)
  · intro v hv
    have hvf : v = f := by simpa using hv
    exact hvf ▸ hfF
  · rintro u ⟨hu, hu'⟩
    exact absurd (by simpa using hu) hu'
  · rintro u ⟨hu, hu'⟩
    exact absurd (by simpa using hu) hu'

omit [Fintype V] [DecidableEq V] in
/-- Package a single vertex `f ∈ F` copying an antipath end `x` into the fourth attachment
outcome. -/
private theorem conclusion_four {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K F : Set V} {f : V} (hfF : f ∈ F)
    {x y : V} {Q' : List V}
    (hchoice : ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
      (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)))
    (hsame : ∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
      (G.Adj f w ↔ G.Adj x w))
    (hwit : ∃ w, (w ∈ Q₁ ∨ w ∈ Q₂) ∧ w ∉ Q' ∧ w ≠ x ∧ ¬ G.Adj f w) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F :=
  Or.inr (Or.inr (Or.inr ⟨x, y, Q', hchoice, f, hfF, hsame, hwit⟩))

/-- A track with at least two vertices has distinct ends. -/
private theorem track_ends_ne' {n : ℕ} {H : SimpleGraph (Fin n)} {q : List (Fin n)} {u v : Fin n}
    (hq : IsTrackFrom H q u v) (h2 : 2 ≤ q.length) : u ≠ v := by
  have h0 : q[0]'(by omega) = u := track_head hq (by omega)
  have hl : q[q.length - 1]'(by omega) = v := by
    have h' := hq.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  intro hne
  obtain ⟨⟨-, hnd, -⟩, -, -⟩ := hq
  have heq : q[0]'(by omega) = q[q.length - 1]'(by omega) := by rw [h0, hl, hne]
  have h0eq : (0 : ℕ) = q.length - 1 := (List.Nodup.getElem_inj_iff hnd).mp heq
  omega

/-! ### The four branch-attachment alternatives -/

/-- The four branch-attachment alternatives returned by `NonlocalPathOutcome`. -/
private abbrev Alt {n : ℕ} (D : SimpleGraph V) (K : Set V) (N : Fin n → Set V)
    (P : List V) (p₁ p₂ : V) (d₁ d₂ : Fin n) (R : List V) (r₁ r₂ : V) : Prop :=
  ((∀ x ∈ N d₁ \ {r₁}, D.Adj p₁ x) ∧
    (∃ x ∈ {y : V | y ∈ R} \ {r₁}, D.Adj p₂ x) ∧
    (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → D.Adj x y →
      (x = p₁ ∧ y ∈ N d₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
  ((∀ x ∈ N d₁ \ {r₁}, D.Adj p₁ x) ∧ (∀ x ∈ N d₂ \ {r₂}, D.Adj p₂ x) ∧
    (∀ x ∈ P, ∀ y ∈ K, D.Adj x y →
      (x = p₁ ∧ y ∈ N d₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N d₂ \ {r₂}) ∨
      (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
    (Even (pathLength P) ↔ Even (pathLength R))) ∨
  (p₁ = p₂ ∧ (∀ x ∈ (N d₁ ∪ N d₂) \ {r₁, r₂}, D.Adj p₁ x) ∧
    (∀ y ∈ K, D.Adj p₁ y → y ∈ N d₁ ∪ N d₂ ∪ {z : V | z ∈ R}) ∧
    Even (pathLength R)) ∨
  (r₁ = r₂ ∧ (∀ x ∈ N d₁ \ {r₁}, D.Adj p₁ x) ∧ (∀ x ∈ N d₂ \ {r₂}, D.Adj p₂ x) ∧
    (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → D.Adj x y →
      (x = p₁ ∧ y ∈ N d₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N d₂ \ {r₂})) ∧
    Even (pathLength P))

omit [Fintype V] [DecidableEq V] in
/-- Reading off the unique vertex of a one-vertex branch image. -/
private theorem inter_triple {N₁ : Set V} {Q : List V} {u v w : V} (hN : N₁ = ({u, v, w} : Set V))
    (hu : u ∉ Q) (hv : v ∉ Q) (hw : w ∈ Q) {r : V}
    (h : N₁ ∩ {x : V | x ∈ Q} = ({r} : Set V)) : r = w := by
  have hh : N₁ ∩ {x : V | x ∈ Q} = ({w} : Set V) := by
    rw [hN]
    ext z
    constructor
    · rintro ⟨hz, hzQ⟩
      rcases hz with h | h | h
      · exact absurd (h ▸ hzQ) hu
      · exact absurd (h ▸ hzQ) hv
      · exact h
    · intro hz
      have : z = w := hz
      subst this
      exact ⟨by simp, hw⟩
  rw [hh] at h
  exact (Set.singleton_eq_singleton_iff.mp h).symm

omit [DecidableEq V] [Fintype V] in
/-- Neighbour bounds for a single vertex `f` attaching along a one-edge branch carrying `v`. -/
private theorem square_sets {D : SimpleGraph V} {n : ℕ} {K : Set V} (N : Fin n → Set V)
    {P : List V} {p₁ p₂ f : V} (hp₁ : p₁ = f) (hp₂ : p₂ = f) (hfP : f ∈ P)
    (d₁ d₂ : Fin n) {R : List V} {r₁ r₂ v : V}
    (hRset : {x : V | x ∈ R} = ({v} : Set V))
    (hv₁ : v ∈ N d₁) (hv₂ : v ∈ N d₂)
    (hr₁ : N d₁ ∩ {x : V | x ∈ R} = ({r₁} : Set V))
    (hr₂ : N d₂ ∩ {x : V | x ∈ R} = ({r₂} : Set V))
    (halt : Alt D K N P p₁ p₂ d₁ d₂ R r₁ r₂) :
    (∀ w ∈ (N d₁ ∪ N d₂) \ ({v} : Set V), D.Adj f w) ∧
      (∀ w ∈ K, D.Adj f w → w ∈ N d₁ ∪ N d₂) := by
  classical
  rw [hp₁, hp₂] at halt
  have key : ∀ (M : Set V), v ∈ M → M ∩ {x : V | x ∈ R} = ({v} : Set V) := by
    intro M hM
    rw [hRset]
    ext z
    exact ⟨fun hz => hz.2, fun hz => ⟨(Set.mem_singleton_iff.mp hz) ▸ hM, hz⟩⟩
  have e₁ : r₁ = v := by
    have := (key (N d₁) hv₁).symm.trans hr₁
    exact (Set.singleton_eq_singleton_iff.mp this).symm
  have e₂ : r₂ = v := by
    have := (key (N d₂) hv₂).symm.trans hr₂
    exact (Set.singleton_eq_singleton_iff.mp this).symm
  rw [e₁, e₂] at halt
  rcases halt with ⟨-, ⟨z, hz, -⟩, -⟩ | ⟨hs₁, hs₂, hall, -⟩ | ⟨-, hs, hall, -⟩ |
    ⟨-, hs₁, hs₂, hall, -⟩
  · rw [hRset] at hz
    exact absurd (Set.mem_singleton_iff.mp hz.1) hz.2
  · refine ⟨?_, ?_⟩
    · rintro w ⟨hw, hwv⟩
      rcases hw with hw | hw
      · exact hs₁ w ⟨hw, hwv⟩
      · exact hs₂ w ⟨hw, hwv⟩
    · intro w hwK hadj
      rcases hall f hfP w hwK hadj with ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩ | ⟨-, hw⟩
      · exact Or.inl hw.1
      · exact Or.inr hw.1
      · exact Or.inl (hw ▸ hv₁)
      · exact Or.inl (hw ▸ hv₁)
  · refine ⟨?_, ?_⟩
    · rintro w ⟨hw, hwv⟩
      refine hs w ⟨hw, ?_⟩
      rintro (h | h)
      · exact hwv h
      · exact hwv h
    · intro w hwK hadj
      rcases hall w hwK hadj with hw | hw
      · exact hw
      · rw [hRset] at hw
        exact Or.inl ((Set.mem_singleton_iff.mp hw) ▸ hv₁)
  · refine ⟨?_, ?_⟩
    · rintro w ⟨hw, hwv⟩
      rcases hw with hw | hw
      · exact hs₁ w ⟨hw, hwv⟩
      · exact hs₂ w ⟨hw, hwv⟩
    · intro w hwK hadj
      by_cases hwr : w = v
      · exact Or.inl (hwr ▸ hv₁)
      · rcases hall f hfP w hwK hwr hadj with ⟨-, hw⟩ | ⟨-, hw⟩
        · exact Or.inl hw.1
        · exact Or.inr hw.1

omit [DecidableEq V] [Fintype V] in
/-- Neighbour bounds for a single vertex `f` attaching along an odd diagonal branch carrying `Q`. -/
private theorem diagonal_sets {D : SimpleGraph V} {n : ℕ} {K : Set V} (N : Fin n → Set V)
    {P : List V} {p₁ p₂ f : V} (hp₁ : p₁ = f) (hp₂ : p₂ = f) (hfP : f ∈ P)
    (hPlen : pathLength P = 0)
    (d₁ d₂ : Fin n) {R Q : List V} {r₁ r₂ : V}
    (hRset : {x : V | x ∈ R} = {x : V | x ∈ Q})
    (hRlist : IsPathList D R) (hQlist : IsPathList D Q) (hQodd : Odd (pathLength Q))
    (hr12 : r₁ ≠ r₂)
    (halt : Alt D K N P p₁ p₂ d₁ d₂ R r₁ r₂) :
    (∀ w ∈ N d₁ \ ({r₁} : Set V), D.Adj f w) ∧
      (∀ w ∈ K, D.Adj f w → w ∈ (N d₁ \ ({r₁} : Set V)) ∪ ({r₁} ∪ {x : V | x ∈ Q})) := by
  classical
  rw [hp₁, hp₂] at halt
  have hRQ : pathLength R = pathLength Q :=
    pathLength_eq_of_support hQlist hRlist hRset
  have hnoteven : ¬ Even (pathLength R) := by
    rw [hRQ]
    exact Nat.not_even_iff_odd.mpr hQodd
  rcases halt with ⟨hs, -, hall⟩ | ⟨-, -, -, hpar⟩ | ⟨-, -, -, hev⟩ | ⟨heq, -⟩
  · refine ⟨hs, ?_⟩
    intro w hwK hadj
    by_cases hwr : w = r₁
    · exact Or.inr (Or.inl hwr)
    · rcases hall f hfP w hwK hwr hadj with ⟨-, hw⟩ | ⟨-, hw⟩
      · exact Or.inl hw
      · exact Or.inr (Or.inr (hRset ▸ hw.1))
  · exact absurd (hpar.mp (by simp [hPlen])) hnoteven
  · exact absurd hev hnoteven
  · exact absurd heq hr12

/-! ### Small set manipulations -/

omit [Fintype V] [DecidableEq V] in
/-- Trading a union description of the neighbour set for an `insert` description. -/
private theorem sets_of_union {D : SimpleGraph V} {K M₁ M₂ S : Set V} {f v : V}
    (hsup : ∀ w ∈ (M₁ ∪ M₂) \ ({v} : Set V), D.Adj f w)
    (hsub : ∀ w ∈ K, D.Adj f w → w ∈ M₁ ∪ M₂)
    (hunion : M₁ ∪ M₂ = insert v S) (hvS : v ∉ S) :
    (∀ w ∈ S, D.Adj f w) ∧ (∀ w ∈ K, D.Adj f w → w ∈ insert v S) := by
  refine ⟨fun w hw => hsup w ⟨?_, ?_⟩, fun w hw hadj => hunion ▸ hsub w hw hadj⟩
  · rw [hunion]; exact Set.mem_insert_of_mem v hw
  · intro h
    exact hvS ((Set.mem_singleton_iff.mp h) ▸ hw)

omit [Fintype V] [DecidableEq V] in
/-- Removing the shared vertex from a triangle. -/
private theorem triple_diff {u v w : V} (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w} : Set V) \ ({w} : Set V) = ({u, v} : Set V) := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨(rfl | rfl | rfl), hz⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hz
  · rintro (hz | hz)
    · exact ⟨Or.inl hz, hz ▸ huw⟩
    · exact ⟨Or.inr (Or.inl hz), hz ▸ hvw⟩

omit [Fintype V] [DecidableEq V] in
/-- The `T ∩ W ⊆ S` side condition of `adj_iff_of_compl_neighbour_bounds`, for a one-edge branch. -/
private theorem tw_square {W S : Set V} {v : V} (hv : v ∉ W) :
    ∀ z ∈ W, z ∈ insert v S → z ∈ S := by
  intro z hz hzT
  rcases hzT with h | h
  · exact absurd ((Set.mem_singleton_iff.mp h) ▸ hz) hv
  · exact h

omit [Fintype V] [DecidableEq V] in
/-- The `T ∩ W ⊆ S` side condition of `adj_iff_of_compl_neighbour_bounds`, for a long branch. -/
private theorem tw_diagonal {W S : Set V} {e : V} {Q : List V} (he : e ∉ W) (hQ : ∀ z ∈ Q, z ∉ W) :
    ∀ z ∈ W, z ∈ S ∪ (({e} : Set V) ∪ {x : V | x ∈ Q}) → z ∈ S := by
  intro z hz hzT
  rcases hzT with h | (h | h)
  · exact h
  · exact absurd ((Set.mem_singleton_iff.mp h) ▸ hz) he
  · exact absurd hz (hQ z h)

omit [Fintype V] [DecidableEq V] in
/-- A vertex outside `K` is `G`-adjacent to everything in `K` that it does not see in `G̅`. -/
private theorem adj_of_not_mem {G : SimpleGraph V} {K T : Set V} {f w : V} (hfK : f ∉ K)
    (hwK : w ∈ K)
    (hsub : ∀ z ∈ K, Gᶜ.Adj f z → z ∈ T) (hwT : w ∉ T) : G.Adj f w := by
  by_contra hadj
  exact hwT (hsub w hwK ((G.compl_adj f w).mpr ⟨fun h => hfK (h ▸ hwK), hadj⟩))

omit [Fintype V] [DecidableEq V] in
/-- Union of the first two corner triangles in the complement dictionary. -/
private theorem union_c12 (a₂ b₁ b₂ x₁ x₂ : V) :
    ({b₁, b₂, x₁} : Set V) ∪ ({b₁, a₂, x₂} : Set V) =
      insert b₁ ({a₂, b₂, x₁, x₂} : Set V) := by
  ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

omit [Fintype V] [DecidableEq V] in
/-- Union of the second and third corner triangles in the complement dictionary. -/
private theorem union_c23 (a₁ b₁ a₂ x₂ y₁ : V) :
    ({b₁, a₂, x₂} : Set V) ∪ ({a₁, a₂, y₁} : Set V) =
      insert a₂ ({a₁, b₁, y₁, x₂} : Set V) := by
  ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

omit [Fintype V] [DecidableEq V] in
/-- Union of the third and fourth corner triangles in the complement dictionary. -/
private theorem union_c34 (a₁ a₂ b₂ y₁ y₂ : V) :
    ({a₁, a₂, y₁} : Set V) ∪ ({a₁, b₂, y₂} : Set V) =
      insert a₁ ({a₂, b₂, y₁, y₂} : Set V) := by
  ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

omit [Fintype V] [DecidableEq V] in
/-- Union of the fourth and first corner triangles in the complement dictionary. -/
private theorem union_c41 (a₁ b₁ b₂ x₁ y₂ : V) :
    ({a₁, b₂, y₂} : Set V) ∪ ({b₁, b₂, x₁} : Set V) =
      insert b₂ ({a₁, b₁, x₁, y₂} : Set V) := by
  ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-! ### Enlargement, copy, and branch outcome helpers -/

omit [DecidableEq V] [Fintype V] in
/-- A path between two cliques on no common branch yields a `K₄`-enlargement in `D`. -/
private theorem nonlocal_enlargement_gap [Finite V]
    (D : SimpleGraph V) (hD : IsBerge D)
    {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V) (phi : H.lineGraph ≃g D.induce K)
    (happ : IsAppearance D (⊤ : SimpleGraph (Fin 4)) H K)
    (N : Fin n → Set V)
    (hN : ∀ c : Fin n, N c =
      {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ v = (↑(phi ⟨e, he⟩) : V)})
    (P : List V) (p₁ p₂ : V) (hP : IsPathFrom D P p₁ p₂)
    (u₁ u₂ : Fin n)
    (hnobranch : ¬ ∃ q : List (Fin n), IsBranch H q ∧ u₁ ∈ q ∧ u₂ ∈ q)
    (hc₁ : ∀ x ∈ N u₁, D.Adj p₁ x) (hc₂ : ∀ x ∈ N u₂, D.Adj p₂ x)
    (hother : ∀ x ∈ P, ∀ y ∈ K, D.Adj x y → (x = p₁ ∧ y ∈ N u₁) ∨ (x = p₂ ∧ y ∈ N u₂)) :
    ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ Appears D J' :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  exists_enlargement_of_clique_attachment_path D hD H K phi happ N hN P p₁ p₂ hP u₁ u₂ hnobranch
    hc₁ hc₂ hother

omit [DecidableEq V] [Fintype V] in
/-- A vertex `f ∈ F` copying an antipath end `x` on the rest of the knot either resolves the knot
or misses another vertex on the antipath of `x`. -/
private theorem resolves_or_nonneighbour_choice [Finite V]
    (G : SimpleGraph V)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (F : Set V) (f : V) (hfF : f ∈ F)
    (x y : V) (Q' : List V)
    (hchoice : ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
      (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)))
    (hsame : ∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
      (G.Adj f w ↔ G.Adj x w)) :
    (∃ g ∈ F, ResolvesKnot G P₁ P₂ Q₁ Q₂ (G.neighborSet g ∩ K)) ∨
      (∃ w, (w ∈ Q₁ ∨ w ∈ Q₂) ∧ w ∉ Q' ∧ w ≠ x ∧ ¬ G.Adj f w) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, -, -, hdisj, -⟩ := knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  rcases hchoice with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨e1, e2, e3⟩ := h <;> subst e1 <;> subst e2 <;> subst e3
  · rcases resolves_or_nonneighbour G P₁ P₂ Q₁ Q'
      a₁ b₁ a₂ b₂ x y x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ K hK F f hfF x y Q' Q₁
      (Or.inl rfl) hsame with hres | ⟨w, hwQ, hwx, hwadj⟩
    · exact Or.inl hres
    · exact Or.inr ⟨w, Or.inl hwQ, hdisj w hwQ, hwx, hwadj⟩
  · rcases resolves_or_nonneighbour G P₁ P₂ Q₁ Q'
      a₁ b₁ a₂ b₂ y x x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ K hK F f hfF x y Q' Q₁
      (Or.inr (Or.inl rfl)) hsame with hres | ⟨w, hwQ, hwx, hwadj⟩
    · exact Or.inl hres
    · exact Or.inr ⟨w, Or.inl hwQ, hdisj w hwQ, hwx, hwadj⟩
  · rcases resolves_or_nonneighbour G P₁ P₂ Q' Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x y hknot hP₁ hP₂ hQ₁ hQ₂ K hK F f hfF x y Q' Q₂
      (Or.inr (Or.inr (Or.inl rfl))) hsame with hres | ⟨w, hwQ, hwx, hwadj⟩
    · exact Or.inl hres
    · exact Or.inr ⟨w, Or.inr hwQ, fun hc => hdisj w hc hwQ, hwx, hwadj⟩
  · rcases resolves_or_nonneighbour G P₁ P₂ Q' Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ y x hknot hP₁ hP₂ hQ₁ hQ₂ K hK F f hfF x y Q' Q₂
      (Or.inr (Or.inr (Or.inr rfl))) hsame with hres | ⟨w, hwQ, hwx, hwadj⟩
    · exact Or.inl hres
    · exact Or.inr ⟨w, Or.inr hwQ, fun hc => hdisj w hc hwQ, hwx, hwadj⟩

omit [DecidableEq V] [Fintype V] in
/-- Turn a one-edge branch attachment of `f ∈ F` into the second attachment outcome. -/
private theorem outcome_of_square_branch {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K F : Set V} {f : V} (hfF : f ∈ F) (hfK : f ∉ K)
    {n : ℕ} {N : Fin n → Set V} {P : List V} {p₁ p₂ : V} (hp₁ : p₁ = f) (hp₂ : p₂ = f)
    (hfP : f ∈ P) {d₁ d₂ : Fin n} {R : List V} {r₁ r₂ : V}
    (hr₁ : N d₁ ∩ {x : V | x ∈ R} = ({r₁} : Set V))
    (hr₂ : N d₂ ∩ {x : V | x ∈ R} = ({r₂} : Set V))
    (halt : Alt Gᶜ K N P p₁ p₂ d₁ d₂ R r₁ r₂)
    {a a' : V} {Pa Pa' : List V} {S : Set V}
    (hchoice : ((a, Pa, Pa') = (a₁, P₁, P₂) ∨ (a, Pa, Pa') = (b₁, P₁, P₂) ∨
      (a, Pa, Pa') = (a₂, P₂, P₁) ∨ (a, Pa, Pa') = (b₂, P₂, P₁)))
    (hRs : {x : V | x ∈ R} = ({a} : Set V)) (ha₁ : a ∈ N d₁) (ha₂ : a ∈ N d₂)
    (hunion : N d₁ ∪ N d₂ = insert a S) (haS : a ∉ S)
    (hWK : ({v : V | v ∈ Pa'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V) ⊆ K)
    (haW : a ∉ ({v : V | v ∈ Pa'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V))
    (hna : ∀ w ∈ ({v : V | v ∈ Pa'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      Gᶜ.Adj a w ↔ w ∈ S)
    (ha'P : a' ∈ Pa) (ha'a : a' ≠ a) (ha'K : a' ∈ K) (ha'T : a' ∉ insert a S) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  obtain ⟨hsupA, hsubA⟩ := square_sets N hp₁ hp₂ hfP d₁ d₂ hRs ha₁ ha₂ hr₁ hr₂ halt
  obtain ⟨hsup, hsub⟩ := sets_of_union hsupA hsubA hunion haS
  exact conclusion_two hfF hchoice
    (adj_iff_of_compl_neighbour_bounds hfK hsup hsub (tw_square haW) hna hWK haW)
    ha'P ha'a (adj_of_not_mem hfK ha'K hsub ha'T)

omit [DecidableEq V] [Fintype V] in
/-- Turn an odd diagonal branch attachment of `f ∈ F` into the first or fourth outcome. -/
private theorem outcome_of_diagonal_branch [Finite V] {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    {K F : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K) {f : V} (hfF : f ∈ F) (hfK : f ∉ K)
    {n : ℕ} {N : Fin n → Set V} {P : List V} {p₁ p₂ : V} (hp₁ : p₁ = f) (hp₂ : p₂ = f)
    (hfP : f ∈ P) (hPlen : pathLength P = 0) {d₁ d₂ : Fin n} {R Q Q' : List V} {r₁ r₂ x y : V}
    {S : Set V} (hRlist : IsPathList Gᶜ R) (hQlist : IsPathList Gᶜ Q) (hQodd : Odd (pathLength Q))
    (hRs : {v : V | v ∈ R} = {v : V | v ∈ Q}) (hrr₁ : r₁ = x) (hrr₂ : r₂ = y) (hxy : x ≠ y)
    (halt : Alt Gᶜ K N P p₁ p₂ d₁ d₂ R r₁ r₂) (hNd₁ : N d₁ \ ({x} : Set V) = S)
    (hchoice : ((x, y, Q') = (x₁, y₁, Q₂) ∨ (x, y, Q') = (y₁, x₁, Q₂) ∨
      (x, y, Q') = (x₂, y₂, Q₁) ∨ (x, y, Q') = (y₂, x₂, Q₁)))
    (hWK : ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V) ⊆ K)
    (hxW : x ∉ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V))
    (hQW : ∀ z ∈ Q, z ∉ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V))
    (hnx : ∀ w ∈ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q'} : Set V),
      Gᶜ.Adj x w ↔ w ∈ S) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  obtain ⟨hsupA, hsubA⟩ := diagonal_sets N hp₁ hp₂ hfP hPlen d₁ d₂ hRs hRlist hQlist hQodd
    (by rw [hrr₁, hrr₂]; exact hxy) halt
  rw [hrr₁, hNd₁] at hsupA hsubA
  have hsame := adj_iff_of_compl_neighbour_bounds hfK hsupA hsubA (tw_diagonal hxW hQW) hnx hWK hxW
  rcases resolves_or_nonneighbour_choice G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂
    hQ₁ hQ₂ K hK F f hfF x y Q' hchoice hsame with hres | hnadj
  · exact Or.inl hres
  · exact conclusion_four hfF hchoice hsame hnadj

omit [DecidableEq V] [Fintype V] in
/-- A path whose vertices all lie in `{f}` has both ends equal to `f` and length zero. -/
private theorem singleton_path_eq {D : SimpleGraph V} {P : List V} {p₁ p₂ f : V}
    (hPfrom : IsPathFrom D P p₁ p₂) (hPF : ∀ x ∈ P, x ∈ ({f} : Set V)) :
    p₁ = f ∧ p₂ = f ∧ f ∈ P ∧ pathLength P = 0 := by
  have hp₁ : p₁ = f := by simpa using hPF p₁ (isPathFrom_ends_mem hPfrom).1
  have hp₂ : p₂ = f := by simpa using hPF p₂ (isPathFrom_ends_mem hPfrom).2
  have hfP : f ∈ P := hp₁ ▸ (isPathFrom_ends_mem hPfrom).1
  refine ⟨hp₁, hp₂, hfP, ?_⟩
  have hnd' := hPfrom.nodup
  have hpos : 0 < P.length := List.length_pos_of_mem hfP
  have hlen : P.length = 1 := by
    by_contra hc
    have h2 : 1 < P.length := by omega
    have e0 : P[0]'(by omega) = f := by simpa using hPF _ (List.getElem_mem (by omega))
    have e1 : P[1]'(by omega) = f := by simpa using hPF _ (List.getElem_mem (by omega))
    have := (List.Nodup.getElem_inj_iff hnd').mp (e0.trans e1.symm)
    omega
  simp [pathLength, hlen]

omit [DecidableEq V] [Fintype V] in
/-- A track whose image under `phi` contains a vertex has length at least two. -/
private theorem two_le_length_of_mem_trackEdges {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    {D : SimpleGraph V} (phi : H.lineGraph ≃g D.induce K) {q : List (Fin n)} {Q : List V} {x : V}
    (himg : {v : V | v ∈ Q} = {v : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ v = (↑(phi ⟨e, he⟩) : V)}) (hx : x ∈ Q) : 2 ≤ q.length := by
  by_contra hc
  have hx' : x ∈ {v : V | v ∈ Q} := hx
  rw [himg] at hx'
  obtain ⟨e, he, ⟨i, hi, -⟩, -⟩ := hx'
  omega

omit [DecidableEq V] [Fintype V] in
/-- Handle either orientation of a one-edge branch between `u` and `v`. -/
private theorem outcome_of_square_pair {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V}
    {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V} {K F : Set V} {f : V} (hfF : f ∈ F) (hfK : f ∉ K)
    {n : ℕ} {H : SimpleGraph (Fin n)} {phi : H.lineGraph ≃g Gᶜ.induce K}
    {N : Fin n → Set V} {P : List V} {p₁ p₂ : V} (hp₁ : p₁ = f) (hp₂ : p₂ = f) (hfP : f ∈ P)
    {d₁ d₂ u v : Fin n} {R : List V} {r₁ r₂ : V}
    (hr₁ : N d₁ ∩ {x : V | x ∈ R} = ({r₁} : Set V))
    (hr₂ : N d₂ ∩ {x : V | x ∈ R} = ({r₂} : Set V))
    (halt : Alt Gᶜ K N P p₁ p₂ d₁ d₂ R r₁ r₂)
    (hsq : ∀ (u' v' : Fin n) (huv : s(u', v') ∈ H.edgeSet),
      u' ∈ branchVertices H → v' ∈ branchVertices H →
      ((d₁ = u' ∧ d₂ = v') ∨ (d₁ = v' ∧ d₂ = u')) →
      {x : V | x ∈ R} = ({(↑(phi ⟨s(u', v'), huv⟩) : V)} : Set V))
    (huv : s(u, v) ∈ H.edgeSet) (hu : u ∈ branchVertices H) (hv : v ∈ branchVertices H)
    (hm : (d₁ = u ∧ d₂ = v) ∨ (d₁ = v ∧ d₂ = u))
    {a a' : V} {Pa Pa' : List V} {S : Set V}
    (hchoice : ((a, Pa, Pa') = (a₁, P₁, P₂) ∨ (a, Pa, Pa') = (b₁, P₁, P₂) ∨
      (a, Pa, Pa') = (a₂, P₂, P₁) ∨ (a, Pa, Pa') = (b₂, P₂, P₁)))
    (himg : (↑(phi ⟨s(u, v), huv⟩) : V) = a)
    (hau : a ∈ N u) (hav : a ∈ N v) (hunion : N u ∪ N v = insert a S) (haS : a ∉ S)
    (hWK : ({v : V | v ∈ Pa'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V) ⊆ K)
    (haW : a ∉ ({v : V | v ∈ Pa'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V))
    (hna : ∀ w ∈ ({v : V | v ∈ Pa'} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
      Gᶜ.Adj a w ↔ w ∈ S)
    (ha'P : a' ∈ Pa) (ha'a : a' ≠ a) (ha'K : a' ∈ K) (ha'T : a' ∉ insert a S) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  have hRs : {x : V | x ∈ R} = ({a} : Set V) := by rw [hsq u v huv hu hv hm, himg]
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact outcome_of_square_branch hfF hfK hp₁ hp₂ hfP hr₁ hr₂ halt hchoice hRs hau hav hunion haS
      hWK haW hna ha'P ha'a ha'K ha'T
  · exact outcome_of_square_branch hfF hfK hp₁ hp₂ hfP hr₁ hr₂ halt hchoice hRs hav hau
      (by rw [Set.union_comm]; exact hunion) haS hWK haW hna ha'P ha'a ha'K ha'T

omit [DecidableEq V] [Fintype V] in
/-- A branch of `H` between two adjacent branch-vertices carries the single vertex of `G` given by
that edge. -/
private lemma branch_support_eq_singleton [Finite V] {G : SimpleGraph V} {K : Set V}
    {n : ℕ} {H : SimpleGraph (Fin n)} (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    {d₁ d₂ u v : Fin n} {q : List (Fin n)} {R : List V}
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hqbr : IsBranch H q) (hq2 : 2 ≤ q.length) (hqfrom : IsTrackFrom H q d₁ d₂)
    (hRset : {x : V | x ∈ R} = {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (huv : s(u, v) ∈ H.edgeSet) (hu : u ∈ branchVertices H) (hv : v ∈ branchVertices H)
    (hm : (d₁ = u ∧ d₂ = v) ∨ (d₁ = v ∧ d₂ = u)) :
    {x : V | x ∈ R} = ({(↑(phi ⟨s(u, v), huv⟩) : V)} : Set V) := by
  have := Fintype.ofFinite V
  obtain ⟨hBr, hFrom, hEd⟩ := isBranch_and_trackEdges_pair (H.mem_edgeSet.mp huv) hu hv
  have heq := branch_edges_eq k4_three_connected happ.isBipartiteSubdivision.1
    hqbr hq2 hqfrom hBr (by simp) hFrom hd₁ hd₂
    (hm.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
      (fun ⟨h1, h2⟩ => Or.inr ⟨h2.symm, h1.symm⟩))
  rw [hRset, heq, hEd]
  exact image_singleton_edge phi huv

omit [DecidableEq V] [Fintype V] in
/-- Two branches of `H` with the same ends carry the same vertex set in `G`. -/
private lemma branch_support_eq_of_same_ends [Finite V] {G : SimpleGraph V} {K : Set V}
    {n : ℕ} {H : SimpleGraph (Fin n)} (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    {d₁ d₂ u v : Fin n} {q qq : List (Fin n)} {R QQ : List V}
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hqbr : IsBranch H q) (hq2 : 2 ≤ q.length) (hqfrom : IsTrackFrom H q d₁ d₂)
    (hRset : {x : V | x ∈ R} = {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (hBr : IsBranch H qq) (hFrom : IsTrackFrom H qq u v) (hlen : 2 ≤ qq.length)
    (himg : {x : V | x ∈ QQ} = {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges qq ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (hm : (d₁ = u ∧ d₂ = v) ∨ (d₁ = v ∧ d₂ = u)) : {x : V | x ∈ R} = {x : V | x ∈ QQ} := by
  have := Fintype.ofFinite V
  have heq := branch_edges_eq k4_three_connected happ.isBipartiteSubdivision.1
    hqbr hq2 hqfrom hBr hlen hFrom hd₁ hd₂
    (hm.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩)
      (fun ⟨h1, h2⟩ => Or.inr ⟨h2.symm, h1.symm⟩))
  rw [hRset, heq, ← himg]

omit [DecidableEq V] [Fintype V] in
/-- A vertex distinct from four listed elements avoids their set. -/
private lemma notMem_four {u a b c d : V} (h1 : u ≠ a) (h2 : u ≠ b) (h3 : u ≠ c) (h4 : u ≠ d) :
    u ∉ ({a, b, c, d} : Set V) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; push Not; exact ⟨h1, h2, h3, h4⟩

omit [DecidableEq V] [Fintype V] in
/-- A vertex distinct from five listed elements avoids their set. -/
private lemma notMem_five {u a b c d e : V}
    (h1 : u ≠ a) (h2 : u ≠ b) (h3 : u ≠ c) (h4 : u ≠ d) (h5 : u ≠ e) :
    u ∉ insert a ({b, c, d, e} : Set V) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; push Not; exact ⟨h1, h2, h3, h4, h5⟩

omit [DecidableEq V] [Fintype V] in
/-- Dispatch the four square-edge pairs `{c₁, c₂}`, `{c₂, c₃}`, `{c₃, c₄}`, `{c₄, c₁}` in
`knotAttachmentOutcome_of_branch_case`. -/
private lemma outcome_of_square_edge_case [Finite V]
    {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} {a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V}
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    {K F : Set V} (hK : KnotInduces P₁ P₂ Q₁ Q₂ K) {f : V} (hfF : f ∈ F) (hfK : f ∉ K)
    {n : ℕ} {H : SimpleGraph (Fin n)} (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    {c₁ c₂ c₃ c₄ : Fin n} {N : Fin n → Set V}
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    {P : List V} {p₁ p₂ : V} (hp₁ : p₁ = f) (hp₂ : p₂ = f) (hfP : f ∈ P)
    {d₁ d₂ : Fin n} {q : List (Fin n)} {R : List V} {r₁ r₂ : V}
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hqbr : IsBranch H q) (hq2 : 2 ≤ q.length) (hqfrom : IsTrackFrom H q d₁ d₂)
    (hRset : {x : V | x ∈ R} = {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (hr₁ : N d₁ ∩ {x : V | x ∈ R} = ({r₁} : Set V))
    (hr₂ : N d₂ ∩ {x : V | x ∈ R} = ({r₂} : Set V))
    (halt : Alt Gᶜ K N P p₁ p₂ d₁ d₂ R r₁ r₂)
    (hedge : ((d₁ = c₁ ∧ d₂ = c₂) ∨ (d₁ = c₂ ∧ d₂ = c₁)) ∨
      ((d₁ = c₂ ∧ d₂ = c₃) ∨ (d₁ = c₃ ∧ d₂ = c₂)) ∨
      ((d₁ = c₃ ∧ d₂ = c₄) ∨ (d₁ = c₄ ∧ d₂ = c₃)) ∨
      ((d₁ = c₄ ∧ d₂ = c₁) ∨ (d₁ = c₁ ∧ d₂ = c₄))) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  have := Fintype.ofFinite V
  have hL := shortPathKnotLabels_of_knot hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hK
  obtain ⟨⟨nb₁, na₁, na₂, nb₂⟩, -, -, -, -⟩ := knot_compl_neighbours hknot hP₁ hP₂ hQ₁ hQ₂ hL
  obtain ⟨⟨d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13⟩,
    ⟨d14, d15, d16, d17, d18⟩, ⟨d19, d20, d21, d22⟩, -⟩ := ShortPathKnotLabels.pairwise_ne hL
  obtain ⟨dP1P2, dP1Q1, dP1Q2, dP2Q1, dP2Q2, -, -⟩ := knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have ha₁P : a₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have hb₁P : b₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have ha₂P : a₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  have hb₂P : b₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  have hW₂K : ({v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V) ⊆ K := by
    rw [hK]; rintro z ((hz | hz) | hz)
    exacts [Or.inl (Or.inl (Or.inr hz)), Or.inl (Or.inr hz), Or.inr hz]
  have hW₁K : ({v : V | v ∈ P₁} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V) ⊆ K := by
    rw [hK]; rintro z ((hz | hz) | hz)
    exacts [Or.inl (Or.inl (Or.inl hz)), Or.inl (Or.inr hz), Or.inr hz]
  obtain ⟨-, -, -, -, -, -, hbv, ⟨he12, hi12⟩, ⟨he23, hi23⟩, ⟨he34, hi34⟩, ⟨he41, hi41⟩,
    hNc₁, hNc₂, hNc₃, hNc₄, -, -⟩ := hdict
  have hbc₁ : c₁ ∈ branchVertices H := by rw [hbv]; simp
  have hbc₂ : c₂ ∈ branchVertices H := by rw [hbv]; simp
  have hbc₃ : c₃ ∈ branchVertices H := by rw [hbv]; simp
  have hbc₄ : c₄ ∈ branchVertices H := by rw [hbv]; simp
  have hsq : ∀ (u v : Fin n) (huv : s(u, v) ∈ H.edgeSet), u ∈ branchVertices H →
      v ∈ branchVertices H → ((d₁ = u ∧ d₂ = v) ∨ (d₁ = v ∧ d₂ = u)) →
      {x : V | x ∈ R} = ({(↑(phi ⟨s(u, v), huv⟩) : V)} : Set V) :=
    fun _ _ huv hu hv hm => branch_support_eq_singleton phi happ hd₁ hd₂ hqbr hq2 hqfrom hRset
      huv hu hv hm
  rcases hedge with hm | hm | hm | hm
  · exact outcome_of_square_pair hfF hfK hp₁ hp₂ hfP hr₁ hr₂ halt hsq he12 hbc₁ hbc₂ hm
      (Or.inr (Or.inl rfl)) hi12 (by rw [hNc₁]; simp) (by rw [hNc₂]; simp)
      (by rw [hNc₁, hNc₂]; exact union_c12 a₂ b₁ b₂ x₁ x₂) (notMem_four d8 d9 d10 d12) hW₂K
      (by rintro ((hz | hz) | hz); exacts [dP1P2 b₁ hb₁P hz, dP1Q1 b₁ hb₁P hz, dP1Q2 b₁ hb₁P hz])
      nb₁ ha₁P d1 (by rw [hK]; exact Or.inl (Or.inl (Or.inl ha₁P))) (notMem_five d1 d2 d3 d4 d6)
  · exact outcome_of_square_pair hfF hfK hp₁ hp₂ hfP hr₁ hr₂ halt hsq he23 hbc₂ hbc₃ hm
      (Or.inr (Or.inr (Or.inl rfl))) hi23 (by rw [hNc₂]; simp) (by rw [hNc₃]; simp)
      (by rw [hNc₂, hNc₃]; exact union_c23 a₁ b₁ a₂ x₂ y₁)
      (notMem_four d2.symm d8.symm d16 d17) hW₁K
      (by rintro ((hz | hz) | hz); exacts [dP1P2 a₂ hz ha₂P, dP2Q1 a₂ ha₂P hz, dP2Q2 a₂ ha₂P hz])
      na₂ hb₂P d14.symm (by rw [hK]; exact Or.inl (Or.inl (Or.inr hb₂P)))
      (notMem_five d14.symm d3.symm d9.symm d20 d21)
  · exact outcome_of_square_pair hfF hfK hp₁ hp₂ hfP hr₁ hr₂ halt hsq he34 hbc₃ hbc₄ hm
      (Or.inl rfl) hi34 (by rw [hNc₃]; simp) (by rw [hNc₄]; simp)
      (by rw [hNc₃, hNc₄]; exact union_c34 a₁ a₂ b₂ y₁ y₂) (notMem_four d2 d3 d5 d7) hW₂K
      (by rintro ((hz | hz) | hz); exacts [dP1P2 a₁ ha₁P hz, dP1Q1 a₁ ha₁P hz, dP1Q2 a₁ ha₁P hz])
      na₁ hb₁P d1.symm (by rw [hK]; exact Or.inl (Or.inl (Or.inl hb₁P)))
      (notMem_five d1.symm d8 d9 d11 d13)
  · exact outcome_of_square_pair hfF hfK hp₁ hp₂ hfP hr₁ hr₂ halt hsq he41 hbc₄ hbc₁ hm
      (Or.inr (Or.inr (Or.inr rfl))) hi41 (by rw [hNc₄]; simp) (by rw [hNc₁]; simp)
      (by rw [hNc₄, hNc₁]; exact union_c41 a₁ b₁ b₂ x₁ y₂)
      (notMem_four d3.symm d9.symm d19 d22) hW₁K
      (by rintro ((hz | hz) | hz); exacts [dP1P2 b₂ hz hb₂P, dP2Q1 b₂ hb₂P hz, dP2Q2 b₂ hb₂P hz])
      nb₂ ha₂P d14 (by rw [hK]; exact Or.inl (Or.inl (Or.inr ha₂P)))
      (notMem_five d14 d2.symm d8.symm d15 d18)

omit [DecidableEq V] [Fintype V] in
/-- Handle the branch-attachment alternative for a single vertex `f ∈ F` outside `K`. -/
private theorem knotAttachmentOutcome_of_branch_case [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (F : Set V) (f : V) (hfF : f ∈ F) (hfK : f ∉ K)
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    {P : List V} {p₁ p₂ : V} (hp₁ : p₁ = f) (hp₂ : p₂ = f) (hfP : f ∈ P) (hPlen : pathLength P = 0)
    {d₁ d₂ : Fin n} {q : List (Fin n)} {R : List V} {r₁ r₂ : V}
    (hd₁ : d₁ ∈ branchVertices H) (hd₂ : d₂ ∈ branchVertices H)
    (hqbr : IsBranch H q) (hqfrom : IsTrackFrom H q d₁ d₂)
    (hRlist : IsPathList Gᶜ R)
    (hRset : {x : V | x ∈ R} = {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (hr₁ : N d₁ ∩ {x : V | x ∈ R} = ({r₁} : Set V))
    (hr₂ : N d₂ ∩ {x : V | x ∈ R} = ({r₂} : Set V))
    (halt : Alt Gᶜ K N P p₁ p₂ d₁ d₂ R r₁ r₂) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  have := Fintype.ofFinite V
  classical
  have hL := shortPathKnotLabels_of_knot hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hK
  obtain ⟨-, nx₁, ny₁, nx₂, ny₂⟩ := knot_compl_neighbours hknot hP₁ hP₂ hQ₁ hQ₂ hL
  obtain ⟨⟨-, -, -, -, d5, -, d7⟩, ⟨-, -, d10, -, d12, -⟩,
    ⟨-, -, d16, d17, -⟩, ⟨d19, -, -, d22⟩, -⟩ := ShortPathKnotLabels.pairwise_ne hL
  obtain ⟨-, dP1Q1, dP1Q2, dP2Q1, dP2Q2, dQ1Q2, -⟩ := knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  obtain ⟨⟨-, -, hQ₁odd, hQ₂odd⟩, -⟩ := odd_and_short_of_isKnot G hG P₁ P₂ Q₁ Q₂ hknot
  have ha₁P : a₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have hb₁P : b₁ ∈ P₁ := by rw [hL.P₁_eq]; simp
  have ha₂P : a₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  have hb₂P : b₂ ∈ P₂ := by rw [hL.P₂_eq]; simp
  have hWAK : ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂} : Set V) ⊆ K := by
    rw [hK]; rintro z ((hz | hz) | hz)
    exacts [Or.inl (Or.inl (Or.inl hz)), Or.inl (Or.inl (Or.inr hz)), Or.inr hz]
  have hWBK : ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} : Set V) ⊆ K := by
    rw [hK]; rintro z ((hz | hz) | hz)
    exacts [Or.inl (Or.inl (Or.inl hz)), Or.inl (Or.inl (Or.inr hz)), Or.inl (Or.inr hz)]
  have hQ₁WA : ∀ z ∈ Q₁, z ∉ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₂} : Set V) := by
    rintro z hz ((h | h) | h); exacts [dP1Q1 z h hz, dP2Q1 z h hz, dQ1Q2 z hz h]
  have hQ₂WB : ∀ z ∈ Q₂, z ∉ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} : Set V) := by
    rintro z hz ((h | h) | h); exacts [dP1Q2 z h hz, dP2Q2 z h hz, dQ1Q2 z h hz]
  obtain ⟨-, -, -, -, -, -, hbv, -, -, -, -, hNc₁, hNc₂, hNc₃, hNc₄,
    ⟨q₁, hq₁br, hq₁from, hq₁img⟩, ⟨q₂, hq₂br, hq₂from, hq₂img⟩⟩ := id hdict
  have hq₁2 : 2 ≤ q₁.length := two_le_length_of_mem_trackEdges phi hq₁img hL.x₁_mem
  have hq₂2 : 2 ≤ q₂.length := two_le_length_of_mem_trackEdges phi hq₂img hL.x₂_mem
  have hq2 : 2 ≤ q.length := two_le_length_of_mem_trackEdges phi hRset
    ((by rw [hr₁]; rfl : r₁ ∈ N d₁ ∩ {x : V | x ∈ R}).2)
  have hdne : d₁ ≠ d₂ := track_ends_ne' hqfrom hq2
  have hd₁' : d₁ = c₁ ∨ d₁ = c₂ ∨ d₁ = c₃ ∨ d₁ = c₄ := by rw [hbv] at hd₁; simpa using hd₁
  have hd₂' : d₂ = c₁ ∨ d₂ = c₂ ∨ d₂ = c₃ ∨ d₂ = c₄ := by rw [hbv] at hd₂; simpa using hd₂
  have hsqCase := fun hedge => outcome_of_square_edge_case hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len
    hK hfF hfK phi happ hdict hp₁ hp₂ hfP hd₁ hd₂ hqbr hq2 hqfrom hRset hr₁ hr₂ halt hedge
  rcases hd₁' with e₁ | e₁ | e₁ | e₁ <;> rcases hd₂' with e₂ | e₂ | e₂ | e₂
  · exact absurd (e₁.trans e₂.symm) hdne
  · exact hsqCase (Or.inl (Or.inl ⟨e₁, e₂⟩))
  · have hRs := branch_support_eq_of_same_ends phi happ hd₁ hd₂ hqbr hq2 hqfrom hRset
      hq₁br hq₁from hq₁2 hq₁img (Or.inl ⟨e₁, e₂⟩)
    exact outcome_of_diagonal_branch hknot hP₁ hP₂ hQ₁ hQ₂ hK hfF hfK hp₁ hp₂ hfP hPlen
      hRlist hQ₁.isPathList hQ₁odd hRs
      (inter_triple (e₁ ▸ hNc₁) (dP1Q1 b₁ hb₁P) (dP2Q1 b₂ hb₂P) hL.x₁_mem (hRs ▸ hr₁))
      (inter_triple (e₂ ▸ hNc₃) (dP1Q1 a₁ ha₁P) (dP2Q1 a₂ ha₂P) hL.y₁_mem (hRs ▸ hr₂))
      hL.x₁_ne_y₁ halt (by rw [e₁, hNc₁]; exact triple_diff d10 d19) (Or.inl rfl) hWAK
      (hQ₁WA x₁ hL.x₁_mem) hQ₁WA nx₁
  · exact hsqCase (Or.inr (Or.inr (Or.inr (Or.inr ⟨e₁, e₂⟩))))
  · exact hsqCase (Or.inl (Or.inr ⟨e₁, e₂⟩))
  · exact absurd (e₁.trans e₂.symm) hdne
  · exact hsqCase (Or.inr (Or.inl (Or.inl ⟨e₁, e₂⟩)))
  · have hRs := branch_support_eq_of_same_ends phi happ hd₁ hd₂ hqbr hq2 hqfrom hRset
      hq₂br hq₂from hq₂2 hq₂img (Or.inl ⟨e₁, e₂⟩)
    exact outcome_of_diagonal_branch hknot hP₁ hP₂ hQ₁ hQ₂ hK hfF hfK hp₁ hp₂ hfP hPlen
      hRlist hQ₂.isPathList hQ₂odd hRs
      (inter_triple (e₁ ▸ hNc₂) (dP1Q2 b₁ hb₁P) (dP2Q2 a₂ ha₂P) hL.x₂_mem (hRs ▸ hr₁))
      (inter_triple (e₂ ▸ hNc₄) (dP1Q2 a₁ ha₁P) (dP2Q2 b₂ hb₂P) hL.y₂_mem (hRs ▸ hr₂))
      hL.x₂_ne_y₂ halt (by rw [e₁, hNc₂]; exact triple_diff d12 d17)
      (Or.inr (Or.inr (Or.inl rfl))) hWBK (hQ₂WB x₂ hL.x₂_mem) hQ₂WB nx₂
  · have hRs := branch_support_eq_of_same_ends phi happ hd₁ hd₂ hqbr hq2 hqfrom hRset
      hq₁br hq₁from hq₁2 hq₁img (Or.inr ⟨e₁, e₂⟩)
    exact outcome_of_diagonal_branch hknot hP₁ hP₂ hQ₁ hQ₂ hK hfF hfK hp₁ hp₂ hfP hPlen
      hRlist hQ₁.isPathList hQ₁odd hRs
      (inter_triple (e₁ ▸ hNc₃) (dP1Q1 a₁ ha₁P) (dP2Q1 a₂ ha₂P) hL.y₁_mem (hRs ▸ hr₁))
      (inter_triple (e₂ ▸ hNc₁) (dP1Q1 b₁ hb₁P) (dP2Q1 b₂ hb₂P) hL.x₁_mem (hRs ▸ hr₂))
      hL.x₁_ne_y₁.symm halt (by rw [e₁, hNc₃]; exact triple_diff d5 d16) (Or.inr (Or.inl rfl))
      hWAK (hQ₁WA y₁ hL.y₁_mem) hQ₁WA ny₁
  · exact hsqCase (Or.inr (Or.inl (Or.inr ⟨e₁, e₂⟩)))
  · exact absurd (e₁.trans e₂.symm) hdne
  · exact hsqCase (Or.inr (Or.inr (Or.inl (Or.inl ⟨e₁, e₂⟩))))
  · exact hsqCase (Or.inr (Or.inr (Or.inr (Or.inl ⟨e₁, e₂⟩))))
  · have hRs := branch_support_eq_of_same_ends phi happ hd₁ hd₂ hqbr hq2 hqfrom hRset
      hq₂br hq₂from hq₂2 hq₂img (Or.inr ⟨e₁, e₂⟩)
    exact outcome_of_diagonal_branch hknot hP₁ hP₂ hQ₁ hQ₂ hK hfF hfK hp₁ hp₂ hfP hPlen
      hRlist hQ₂.isPathList hQ₂odd hRs
      (inter_triple (e₁ ▸ hNc₄) (dP1Q2 a₁ ha₁P) (dP2Q2 b₂ hb₂P) hL.y₂_mem (hRs ▸ hr₁))
      (inter_triple (e₂ ▸ hNc₂) (dP1Q2 b₁ hb₁P) (dP2Q2 a₂ ha₂P) hL.x₂_mem (hRs ▸ hr₂))
      hL.x₂_ne_y₂.symm halt (by rw [e₁, hNc₄]; exact triple_diff d7 d22)
      (Or.inr (Or.inr (Or.inr rfl))) hWBK (hQ₂WB y₂ hL.y₂_mem) hQ₂WB ny₂
  · exact hsqCase (Or.inr (Or.inr (Or.inl (Or.inr ⟨e₁, e₂⟩))))
  · exact absurd (e₁.trans e₂.symm) hdne

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let a knot have paths of length one, with vertex set `K`,
and let `L(H)` be the appearance of `K₄` in the complement carried by `K`. Suppose `L(H)` is matched
to the knot by `KnotAppearanceDictionary`, with cliques `N c`. Let `f ∈ F` lie outside `K`. If
`NonlocalPathOutcome` holds in the complement for `{f}`, then `KnotAttachmentOutcome` holds for `F`.
-/
theorem knotAttachmentOutcome_of_nonmajor_compl [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (F : Set V) (f : V) (hfF : f ∈ F) (hfK : f ∉ K)
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (h58 : NonlocalPathOutcome Gᶜ H K phi N ({f} : Set V)) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  obtain ⟨P, p₁, p₂, hPfrom, hPF, houtcome⟩ := h58
  obtain ⟨hp₁, hp₂, hfP, hPlen⟩ := singleton_path_eq hPfrom hPF
  rcases houtcome with ⟨u₁, u₂, hnb, hcc₁, hcc₂, hoth⟩ |
      ⟨d₁, d₂, q, R, r₁, r₂, hd₁, hd₂, hqbr, hqfrom, hRlist, hRset, hr₁, hr₂, halt⟩
  · refine absurd ?_ hnoenl
    obtain ⟨m, J', hJ, hApp⟩ := nonlocal_enlargement_gap Gᶜ hG.compl H K phi happ N hdict.1 P
      p₁ p₂ hPfrom u₁ u₂ hnb hcc₁ hcc₂ hoth
    exact ⟨m, J', hJ, Or.inr hApp⟩
  · exact knotAttachmentOutcome_of_branch_case G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len K hK F f hfF hfK H phi happ c₁ c₂ c₃ c₄ N hdict
      hp₁ hp₂ hfP hPlen hd₁ hd₂ hqbr hqfrom hRlist hRset hr₁ hr₂ halt

end PaperLib.PerfectGraph
