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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.NoStripNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Antistrips
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.MergeIntoStrip
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.PathOffStrips
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.PathStripParallel
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.Reindex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# A larger striation from an antirung of attachments

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `F` be a connected set off a striation `L`.
Suppose every connected subset of `F` whose attachments are not local equals `F`, `F` has no
neighbours on the strips, and every vertex of some antirung has a neighbour in `F`. This file shows
that some striation has vertex set `V(L) ∪ F`. By an earlier step, `F` is the vertex set of an odd
path from `r` to `s`, and each antistrip vertex sees `r` or `s` in the same way as it sees the two
ends of some strip. Each antistrip `Tⱼ` splits into two offspring: the part covered by antirungs
whose first end is adjacent to `r`, and the part covered by antirungs whose first end is adjacent to
`s`. The path strip `({r}, interior, {s})` is parallel to the first offspring and co-parallel to the
second. If every old strip forms a twist with the path strip on two offspring, then the old strips,
the path strip and the nonempty offspring form a striation. Otherwise `r` and `s` copy the ends of
some old strip on every antistrip, and the path can be added to that strip.

## Main results

* `exists_striation_on_union_of_attached_antirung`: the larger striation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The offspring of the `p.1`-th antistrip determined by the path end `p.2`. -/
private def offAt (Gx : SimpleGraph V) {n : ℕ} (T : Fin n → Set V × Set V × Set V) (r s : V)
    (p : Fin n × Bool) : Set V × Set V × Set V :=
  offspring Gx (T p.1) (pathEndNeighbours Gx r s p.2)

/-- The vertex set of the offspring of the `p.1`-th antistrip for path end `p.2`. -/
private def offVertsAt (Gx : SimpleGraph V) {n : ℕ} (T : Fin n → Set V × Set V × Set V) (r s : V)
    (p : Fin n × Bool) : Set V :=
  offspringVertices Gx (T p.1) (pathEndNeighbours Gx r s p.2)

/-- The family of old strips together with the new path strip at `none`. -/
private def stripsWithNew {m : ℕ} (S : Fin m → Set V × Set V × Set V) (R : List V) (r s : V) :
    Option (Fin m) → Set V × Set V × Set V
  | none => pathStrip R r s
  | some i => S i

omit [DecidableEq V] [Fintype V] in
/-- Any two distinct nonempty offspring form a twist with two strips of the enlarged family. -/
private theorem exists_twist_of_ne_offspring {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation Gx S T) {R : List V} {r s : V}
    (hS0par : ∀ j : Fin n, ParallelStripAntistrip Gx (pathStrip R r s) (offAt Gx T r s (j, true)))
    (hS0cop : ∀ j : Fin n, CoParallel Gx (pathStrip R r s) (offAt Gx T r s (j, false)))
    (p q : {p : Fin n × Bool // (offVertsAt Gx T r s p).Nonempty}) (hpq : p ≠ q) :
    ∃ o o' : Option (Fin m), o ≠ o' ∧
      IsTwist Gx (stripsWithNew S R r s o) (stripsWithNew S R r s o')
        (offAt Gx T r s p.1) (offAt Gx T r s q.1) := by
  obtain ⟨-, -, -, -, -, -, -, hm2, -, -, -, hparL, -, htwT_L⟩ := hL
  let i₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨⟨j, b⟩, _hpne⟩ := p
  obtain ⟨⟨j', b'⟩, _hqne⟩ := q
  by_cases hjj : j = j'
  · subst j'
    have hbb : b ≠ b' := fun h => hpq (Subtype.ext (congrArg (Prod.mk j) h))
    have hone : IsTwist Gx (pathStrip R r s) (S i₀) (offAt Gx T r s (j, true))
        (offAt Gx T r s (j, false)) := by
      rcases hparL i₀ j with hp | hp
      · exact Or.inl ⟨Or.inl ⟨hS0par j,
            parallelStripAntistrip_mono hp (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)⟩,
          Or.inr ⟨hS0cop j,
            parallelStripAntistrip_mono hp (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hS0cop j,
            coParallel_mono hp (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)⟩,
          Or.inl ⟨hS0par j,
            coParallel_mono hp (fun _ h => h.2) (fun _ h => h.2) (fun _ h => h.2)⟩⟩
    have hne0 : (none : Option (Fin m)) ≠ some i₀ := by simp
    cases b <;> cases b'
    · exact absurd rfl hbb
    · exact ⟨none, some i₀, hne0, isTwist_swap_antistrips hone⟩
    · exact ⟨none, some i₀, hne0, hone⟩
    · exact absurd rfl hbb
  · have key : ∀ k k' : Fin n, k < k' → ∀ c c' : Bool,
        ∃ o o' : Option (Fin m), o ≠ o' ∧
          IsTwist Gx (stripsWithNew S R r s o) (stripsWithNew S R r s o')
            (offAt Gx T r s (k, c)) (offAt Gx T r s (k', c')) := by
      intro k k' h c c'
      obtain ⟨i, i', hii, htw⟩ := htwT_L k k' h
      exact ⟨some i, some i', by simp [hii], isTwist_offspring _ _ htw⟩
    rcases lt_or_gt_of_ne hjj with h | h
    · exact key j j' h b b'
    · obtain ⟨o, o', hoo, htw⟩ := key j' j h b' b
      exact ⟨o, o', hoo, isTwist_swap_antistrips htw⟩

omit [DecidableEq V] [Fintype V] in
/-- The union of the enlarged strip family and all nonempty offspring equals `V(L) ∪ F`. -/
private theorem vertices_enlarged_striation {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    {R : List V} {r s : V} (hVnew : stripVertices (pathStrip R r s) = F)
    (hcov : ∀ j : Fin n,
      offVertsAt Gx T r s (j, true) ∪ offVertsAt Gx T r s (j, false) = stripVertices (T j)) :
    (⋃ o : Option (Fin m), stripVertices (stripsWithNew S R r s o)) ∪
        (⋃ p : {p : Fin n × Bool // (offVertsAt Gx T r s p).Nonempty},
          stripVertices (offAt Gx T r s p.1)) =
      striationVertices S T ∪ F := by
  have hOVsub : ∀ p : Fin n × Bool, offVertsAt Gx T r s p ⊆ stripVertices (T p.1) :=
    fun _ => offspringVertices_subset _ _
  have hOVeq : ∀ p : Fin n × Bool, stripVertices (offAt Gx T r s p) = offVertsAt Gx T r s p :=
    fun _ => stripVertices_offspring _ _
  refine Set.ext (fun v => ⟨?_, ?_⟩)
  · rintro (hv | hv)
    · obtain ⟨o, ho⟩ := Set.mem_iUnion.mp hv
      cases o with
      | none => exact Or.inr (hVnew ▸ ho)
      | some i => exact Or.inl (Or.inl (Set.mem_iUnion_of_mem i ho))
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hv
      rw [hOVeq] at hp
      exact Or.inl (Or.inr (Set.mem_iUnion_of_mem p.1.1 (hOVsub p.1 hp)))
  · rintro ((hv | hv) | hv)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      exact Or.inl (Set.mem_iUnion_of_mem (some i) hi)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      rw [← hcov j] at hj
      rcases hj with hj | hj
      · exact Or.inr (Set.mem_iUnion_of_mem (⟨(j, true), ⟨v, hj⟩⟩ :
          {p : Fin n × Bool // (offVertsAt Gx T r s p).Nonempty}) (by rw [hOVeq]; exact hj))
      · exact Or.inr (Set.mem_iUnion_of_mem (⟨(j, false), ⟨v, hj⟩⟩ :
          {p : Fin n × Bool // (offVertsAt Gx T r s p).Nonempty}) (by rw [hOVeq]; exact hj))
    · refine Or.inl (Set.mem_iUnion_of_mem none ?_)
      dsimp only [stripsWithNew]
      rw [hVnew]; exact hv

omit [DecidableEq V] [Fintype V] in
/-- Any two distinct offspring of the antistrips are disjoint and complete to each other. -/
private lemma offspring_disjoint_and_complete [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx) (hL : IsStriation Gx S T) (hFsub : F ⊆ (striationVertices S T)ᶜ)
    {R : List V} {r s : V} (hR : IsPathFrom Gx R r s) (hodd : Odd (pathLength R))
    (hRset : {v : V | v ∈ R} = F)
    (hnoS : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (hcover : ∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) → (Gx.Adj r z ∨ Gx.Adj s z))
    (hZ : ∀ (k : Fin n) (z : V), z ∈ (T k).2.1 → (Gx.Adj r z ∧ Gx.Adj s z))
    (hXY : ∀ (k : Fin n) (z : V), z ∈ (T k).1 ∪ (T k).2.2 → ¬ (Gx.Adj r z ∧ Gx.Adj s z))
    (hint : ∀ k : Fin n,
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices (T k)))
    {p q : Fin n × Bool} (hpq : p ≠ q) :
    Disjoint (offVertsAt Gx T r s p) (offVertsAt Gx T r s q) ∧
      Gx.IsCompleteBetween (offVertsAt Gx T r s p) (offVertsAt Gx T r s q) := by
  obtain ⟨-, -, -, hdisjT, -, -, -, -, -, -, hcompT_L, -, -, -⟩ := id hL
  obtain ⟨j, b⟩ := p; obtain ⟨j', b'⟩ := q
  by_cases hjj : j = j'
  · subst j'
    have hbb : b ≠ b' := fun h => hpq (by rw [h])
    have hgapD := offspringVertices_disjoint hG hL hFsub hR hodd hRset hnoS
      hcover hZ hXY hint j
    have hgapC := offspringVertices_complete hG hL hFsub hR hodd hRset hnoS
      hcover hZ hXY hint j
    cases b <;> cases b'
    · exact absurd rfl hbb
    · exact ⟨hgapD.symm, hgapC.symm⟩
    · exact ⟨hgapD, hgapC⟩
    · exact absurd rfl hbb
  · refine ⟨Set.disjoint_of_subset (offspringVertices_subset _ _) (offspringVertices_subset _ _)
      (hdisjT j j' hjj), ?_⟩
    rcases lt_or_gt_of_ne hjj with h | h
    · exact fun _ hx _ hy =>
        hcompT_L j j' h (offspringVertices_subset _ _ hx) (offspringVertices_subset _ _ hy)
    · exact SimpleGraph.IsCompleteBetween.symm Gx fun _ hx _ hy =>
        hcompT_L j' j h (offspringVertices_subset _ _ hx) (offspringVertices_subset _ _ hy)

omit [DecidableEq V] [Fintype V] in
/-- Any two distinct strips among `stripsWithNew S R r s` have two distinct nonempty offspring
forming a twist with them. -/
private lemma exists_twist_of_ne_stripsWithNew {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation Gx S T) {R : List V} {r s : V}
    (hsome : ∀ j : Fin n, ∃ b : Bool, (offVertsAt Gx T r s (j, b)).Nonempty)
    (hbullet : ∀ i : Fin m, ∃ p q : Fin n × Bool, p ≠ q ∧
      (offVertsAt Gx T r s p).Nonempty ∧ (offVertsAt Gx T r s q).Nonempty ∧
      IsTwist Gx (pathStrip R r s) (S i) (offAt Gx T r s p) (offAt Gx T r s q))
    {a b : Option (Fin m)} (hne : a ≠ b) :
    ∃ p q : {p : Fin n × Bool // (offVertsAt Gx T r s p).Nonempty}, p ≠ q ∧
      IsTwist Gx (stripsWithNew S R r s a) (stripsWithNew S R r s b)
        (offAt Gx T r s p.1) (offAt Gx T r s q.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htwS_L, -⟩ := id hL
  rcases a with _ | i <;> rcases b with _ | i'
  · exact absurd rfl hne
  · obtain ⟨p, q, hpq, hpne, hqne, htw⟩ := hbullet i'
    exact ⟨⟨p, hpne⟩, ⟨q, hqne⟩, fun h => hpq (congrArg Subtype.val h), htw⟩
  · obtain ⟨p, q, hpq, hpne, hqne, htw⟩ := hbullet i
    exact ⟨⟨p, hpne⟩, ⟨q, hqne⟩, fun h => hpq (congrArg Subtype.val h), isTwist_swap_strips htw⟩
  · have key : ∀ k k' : Fin m, k < k' →
        ∃ p q : {p : Fin n × Bool // (offVertsAt Gx T r s p).Nonempty}, p ≠ q ∧
          IsTwist Gx (S k) (S k') (offAt Gx T r s p.1) (offAt Gx T r s q.1) := by
      intro k k' h
      obtain ⟨j, j', hjj, htw⟩ := htwS_L k k' h
      obtain ⟨c, hc⟩ := hsome j; obtain ⟨c', hc'⟩ := hsome j'
      exact ⟨⟨(j, c), hc⟩, ⟨(j', c'), hc'⟩,
        fun hcon => hjj (congrArg (fun x => (Subtype.val x).1) hcon), isTwist_offspring _ _ htw⟩
    rcases lt_or_gt_of_ne (fun h => hne (congrArg some h)) with h | h
    · exact key i i' h
    · obtain ⟨p, q, hpq, htw⟩ := key i' i h; exact ⟨p, q, hpq, isTwist_swap_strips htw⟩

omit [DecidableEq V] [Fintype V] in
/-- Assemble a striation on `V(L) ∪ F` when the path strip forms a twist with every old strip. -/
private theorem striation_of_offspring_twists [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx) (hL : IsStriation Gx S T) (hFsub : F ⊆ (striationVertices S T)ᶜ)
    {R : List V} {r s : V} (hR : IsPathFrom Gx R r s) (hodd : Odd (pathLength R))
    (hRset : {v : V | v ∈ R} = F) (hrs : r ≠ s)
    (hnoS : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (hcover : ∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) → (Gx.Adj r z ∨ Gx.Adj s z))
    (hZ : ∀ (k : Fin n) (z : V), z ∈ (T k).2.1 → (Gx.Adj r z ∧ Gx.Adj s z))
    (hXY : ∀ (k : Fin n) (z : V), z ∈ (T k).1 ∪ (T k).2.2 → ¬ (Gx.Adj r z ∧ Gx.Adj s z))
    (hint : ∀ k : Fin n,
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices (T k)))
    (hcov : ∀ j : Fin n,
      offVertsAt Gx T r s (j, true) ∪ offVertsAt Gx T r s (j, false) = stripVertices (T j))
    (hsome : ∀ j : Fin n, ∃ b : Bool, (offVertsAt Gx T r s (j, b)).Nonempty)
    (hS0par : ∀ j : Fin n, ParallelStripAntistrip Gx (pathStrip R r s) (offAt Gx T r s (j, true)))
    (hS0cop : ∀ j : Fin n, CoParallel Gx (pathStrip R r s) (offAt Gx T r s (j, false)))
    (hbullet : ∀ i : Fin m, ∃ p q : Fin n × Bool, p ≠ q ∧
      (offVertsAt Gx T r s p).Nonempty ∧ (offVertsAt Gx T r s q).Nonempty ∧
      IsTwist Gx (pathStrip R r s) (S i) (offAt Gx T r s p) (offAt Gx T r s q)) :
    ∃ (m' n' : ℕ) (S' : Fin m' → Set V × Set V × Set V)
      (T' : Fin n' → Set V × Set V × Set V), IsStriation Gx S' T' ∧
      striationVertices S' T' = striationVertices S T ∪ F := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hSstrip, hTanti, hdisjS, -, hdisjST, hoddS, hoddT, hm2, hn2,
    hantiS_L, -, hparL, -, -⟩ := id hL
  have hVnew : stripVertices (pathStrip R r s) = F := (stripVertices_pathStrip hR).trans hRset
  have hOVsub : ∀ p : Fin n × Bool, offVertsAt Gx T r s p ⊆ stripVertices (T p.1) :=
    fun _ => offspringVertices_subset _ _
  have hOVeq : ∀ p : Fin n × Bool, stripVertices (offAt Gx T r s p) = offVertsAt Gx T r s p :=
    fun _ => stripVertices_offspring _ _
  have hS0pc : ∀ p : Fin n × Bool,
      ParallelStripAntistrip Gx (pathStrip R r s) (offAt Gx T r s p) ∨
        CoParallel Gx (pathStrip R r s) (offAt Gx T r s p) :=
    fun ⟨j, b⟩ => b.casesOn (Or.inr (hS0cop j)) (Or.inl (hS0par j))
  let i₀ : Fin m := ⟨0, by omega⟩; let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := fun h => absurd (congrArg Fin.val h) (by simp [j₀, j₁])
  obtain ⟨b₀, hb₀⟩ := hsome j₀; obtain ⟨b₁, hb₁⟩ := hsome j₁
  have hoffDC : ∀ {p q : Fin n × Bool}, p ≠ q →
      Disjoint (offVertsAt Gx T r s p) (offVertsAt Gx T r s q) ∧
        Gx.IsCompleteBetween (offVertsAt Gx T r s p) (offVertsAt Gx T r s q) :=
    fun hpq => offspring_disjoint_and_complete hG hL hFsub hR hodd hRset hnoS
      hcover hZ hXY hint hpq
  obtain ⟨m', n', S', T', hstr, heq⟩ :=
    isStriation_of_finite_index (G := Gx)
      (ι := Option (Fin m)) (κ := {p : Fin n × Bool // (offVertsAt Gx T r s p).Nonempty})
      (stripsWithNew S R r s) (fun p => offAt Gx T r s p.1)
      (by rintro (_ | i); exacts [pathStrip_isStrip hR hrs, hSstrip i])
      (fun p => offspring_isAntistrip (hTanti p.1.1) _ p.2)
      (by
        rintro (_ | i) (_ | i') hne
        · exact absurd rfl hne
        · dsimp only [stripsWithNew]; rw [hVnew]
          exact Set.disjoint_left.mpr fun _ hv hv' => hFsub hv (stripVertices_S_subset S T i' hv')
        · dsimp only [stripsWithNew]; rw [hVnew]
          exact Set.disjoint_right.mpr fun _ hv hv' => hFsub hv (stripVertices_S_subset S T i hv')
        · exact hdisjS i i' (fun h => hne (by rw [h])))
      (fun p q hpq => by
        rw [hOVeq, hOVeq]; exact (hoffDC (fun h => hpq (Subtype.ext h))).1)
      (by
        rintro (_ | i) p
        · dsimp only [stripsWithNew]; rw [hVnew, hOVeq]
          exact Set.disjoint_left.mpr fun _ hv hv' =>
            hFsub hv (stripVertices_T_subset S T p.1.1 (hOVsub p.1 hv'))
        · dsimp only [stripsWithNew]; rw [hOVeq]
          exact Set.disjoint_of_subset (fun _ h => h) (hOVsub p.1) (hdisjST i p.1.1))
      (by
        rintro (_ | i) q hq
        · refine odd_rung_of_two_complete_antistrips hG (pathStrip_isStrip hR hrs)
            (offspring_isAntistrip (hTanti j₀) _ hb₀) (offspring_isAntistrip (hTanti j₁) _ hb₁)
            (by rw [hVnew, stripVertices_offspring]; exact Set.disjoint_left.mpr fun _ hv hv' =>
              hFsub hv (stripVertices_T_subset S T j₀ (hOVsub (j₀, b₀) hv')))
            (by rw [hVnew, stripVertices_offspring]; exact Set.disjoint_left.mpr fun _ hv hv' =>
              hFsub hv (stripVertices_T_subset S T j₁ (hOVsub (j₁, b₁) hv')))
            (by rw [stripVertices_offspring, stripVertices_offspring]
                exact (hoffDC (p := (j₀, b₀)) (q := (j₁, b₁))
                  (fun h => hj₀₁ (congrArg Prod.fst h))).2)
            (hS0pc (j₀, b₀)) (hS0pc (j₁, b₁)) hq
        · exact hoddS i q hq)
      (fun p q hq => hoddT p.1.1 q (isSRung_of_isSRung_offspring hq))
      ⟨none, some i₀, by simp⟩
      ⟨⟨(j₀, b₀), hb₀⟩, ⟨(j₁, b₁), hb₁⟩,
        fun h => hj₀₁ (congrArg (fun x => (Subtype.val x).1) h)⟩
      (by
        rintro (_ | i) (_ | i') hne
        · exact absurd rfl hne
        · dsimp only [stripsWithNew]; rw [hVnew]; exact hnoS i'
        · dsimp only [stripsWithNew]; rw [hVnew]; exact (hnoS i).symm
        · rcases lt_or_gt_of_ne (fun h => hne (congrArg some h)) with h | h
          · exact hantiS_L i i' h
          · exact (hantiS_L i' i h).symm)
      (fun p q hpq => by
        rw [hOVeq, hOVeq]; exact (hoffDC (fun h => hpq (Subtype.ext h))).2)
      (by
        rintro (_ | i) p
        · exact hS0pc p.1
        · exact parallel_or_coParallel_offspring _ (hparL i p.1.1))
      (fun _ _ hne => exists_twist_of_ne_stripsWithNew hL hsome hbullet hne)
      (exists_twist_of_ne_offspring hL hS0par hS0cop)
  exact ⟨m', n', S', T', hstr, heq.trans (vertices_enlarged_striation hVnew hcov)⟩

omit [DecidableEq V] [Fintype V] in
/-- Either the offspring and the path strip form a larger striation, or the path merges into an
existing strip. -/
private theorem offspring_striation [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V} {F : Set V}
    (hG : IsBerge Gx) (hL : IsStriation Gx S T)
    (hFsub : F ⊆ (striationVertices S T)ᶜ)
    {R : List V} {r s : V}
    (hR : IsPathFrom Gx R r s) (hodd : Odd (pathLength R)) (hRset : {v : V | v ∈ R} = F)
    (hrs : r ≠ s)
    (hnoS : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    (hcover : ∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) → (Gx.Adj r z ∨ Gx.Adj s z))
    (hZ : ∀ (k : Fin n) (z : V), z ∈ (T k).2.1 → (Gx.Adj r z ∧ Gx.Adj s z))
    (hXY : ∀ (k : Fin n) (z : V), z ∈ (T k).1 ∪ (T k).2.2 → ¬ (Gx.Adj r z ∧ Gx.Adj s z))
    (hint : ∀ k : Fin n,
      Gx.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices (T k))) :
    ∃ (m' n' : ℕ) (S' : Fin m' → Set V × Set V × Set V)
      (T' : Fin n' → Set V × Set V × Set V), IsStriation Gx S' T' ∧
      striationVertices S' T' = striationVertices S T ∪ F := by
  have := Fintype.ofFinite V
  classical
  have hXsub : ∀ Tx : Set V × Set V × Set V, Tx.1 ⊆ stripVertices Tx := by
    rintro ⟨X, Z, Y⟩ z hz; exact Or.inl (Or.inl hz)
  have hTanti : ∀ j, IsAntistrip Gx (T j) := hL.2.1
  have hsplit : ∀ (j : Fin n) (Q : List V) (x y : V), IsSRung Gxᶜ (T j) Q →
      IsPathFrom Gxᶜ Q x y → (Gx.Adj r x ∧ Gx.Adj s y) ∨ (Gx.Adj s x ∧ Gx.Adj r y) :=
    fun j Q x y hQ hp => antirung_ends_adj_different_path_ends hG hL hFsub hR hRset
      hnoS hcover hZ hXY j hQ hp
  have hcov : ∀ j : Fin n,
      offVertsAt Gx T r s (j, true) ∪ offVertsAt Gx T r s (j, false) = stripVertices (T j) :=
    fun j => offspringVertices_union_eq (hTanti j) (fun z hz => hcover j z (hXsub (T j) hz))
  have hsome : ∀ j : Fin n, ∃ b : Bool, (offVertsAt Gx T r s (j, b)).Nonempty := by
    intro j
    obtain ⟨Q, hQ⟩ := IsStrip.exists_sRung (hTanti j)
    obtain ⟨a, b, hpath, ha, -, -, -, -⟩ := id hQ
    rcases hcover j a (hXsub (T j) ha) with h | h
    · exact ⟨true, a, Q, hQ, mem_of_head?_eq_some hpath.head?_eq, a, hpath.head?_eq, h⟩
    · exact ⟨false, a, Q, hQ, mem_of_head?_eq_some hpath.head?_eq, a, hpath.head?_eq, h⟩
  have hS0par : ∀ j : Fin n,
      ParallelStripAntistrip Gx (pathStrip R r s) (offAt Gx T r s (j, true)) :=
    fun j => parallel_pathStrip_offspring (hTanti j) (hsplit j) (hZ j) (hXY j) (hint j)
  have hS0cop : ∀ j : Fin n, CoParallel Gx (pathStrip R r s) (offAt Gx T r s (j, false)) :=
    fun j => coParallel_pathStrip_offspring (hTanti j) (hsplit j) (hZ j) (hXY j) (hint j)
  rcases twist_or_copy_of_path_off_strips hG hL hFsub hR hRset hnoS hcover hZ hXY
      hint with hbullet | hmerge
  · exact striation_of_offspring_twists hG hL hFsub hR hodd hRset hrs hnoS hcover hZ hXY hint
      hcov hsome hS0par hS0cop hbullet
  · obtain ⟨i, a, b, hab, hra, hsb⟩ := hmerge
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact exists_striation_on_union_of_copied_ends hG hL hFsub i hnoS hR hrs hRset ha hb
        hra hsb hint
    · refine exists_striation_on_union_of_copied_ends hG hL hFsub i hnoS
        (isPathFrom_reverse hR) (Ne.symm hrs) ?_ hb ha hsb hra ?_
      · rw [← hRset]
        exact Set.ext (fun v => by simp)
      · intro j x hx
        exact hint j (mem_interior_reverse.mp hx)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a striation. Let `F` be a connected
set off the striation such that every connected subset of `F` whose attachments are not local equals
`F`, and suppose `F` has no neighbours on the strips. If every vertex of some antirung has a
neighbour in `F`, then some striation has as its vertex set the vertex set of `(S, T)` together with
`F`. -/
theorem exists_striation_on_union_of_attached_antirung [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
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
    (hno : ∀ k : Fin m, Gx.IsAntiCompleteBetween F (stripVertices (S k)))
    {j : Fin n} {Q : List V} (hQ : IsSRung Gxᶜ (T j) Q)
    (hQall : ∀ v ∈ Q, ∃ f ∈ F, Gx.Adj v f) :
    ∃ (m' n' : ℕ) (S' : Fin m' → Set V × Set V × Set V)
      (T' : Fin n' → Set V × Set V × Set V), IsStriation Gx S' T' ∧
      striationVertices S' T' = striationVertices S T ∪ F := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨R, r, s, hR, hodd, hRset, hrs, hmatch, hint⟩ :=
    oddPath_copying_ends_of_no_strip_neighbours hG hnoenl hnoover hnoovercompl hL hFsub hFconn
        hminEq
      hno hQ hQall
  have hZsub : ∀ (Tx : Set V × Set V × Set V) (z : V), z ∈ Tx.2.1 → z ∈ stripVertices Tx := by
    intro Tx z hz
    obtain ⟨X, Z, Y⟩ := Tx
    exact Set.mem_union_right _ hz
  have hXYsub : ∀ (Tx : Set V × Set V × Set V) (z : V), z ∈ Tx.1 ∪ Tx.2.2 →
      z ∈ stripVertices Tx := by
    intro Tx z hz
    obtain ⟨X, Z, Y⟩ := Tx
    rcases hz with hz | hz
    · exact Set.mem_union_left _ (Set.mem_union_left _ hz)
    · exact Set.mem_union_left _ (Set.mem_union_right _ hz)
  refine offspring_striation hG hL hFsub hR hodd hRset hrs hno ?_ ?_ ?_ hint
  · intro k z hz
    obtain ⟨Sx, a, b, hpar, ha, hb, h1, h2⟩ := hmatch k z hz
    rcases adj_or_adj_of_parallel_or_coParallel hpar ha hb z hz with h | h
    · exact Or.inl (h1.mpr h)
    · exact Or.inr (h2.mpr h)
  · intro k z hz
    obtain ⟨Sx, a, b, hpar, ha, hb, h1, h2⟩ := hmatch k z (hZsub (T k) z hz)
    obtain ⟨hzz, -⟩ := adj_pattern_of_parallel_or_coParallel hpar ha hb
    exact ⟨h1.mpr (hzz z hz).1, h2.mpr (hzz z hz).2⟩
  · intro k z hz
    obtain ⟨Sx, a, b, hpar, ha, hb, h1, h2⟩ := hmatch k z (hXYsub (T k) z hz)
    obtain ⟨-, hxy⟩ := adj_pattern_of_parallel_or_coParallel hpar ha hb
    exact fun hboth => hxy z hz ⟨h1.mp hboth.1, h2.mp hboth.2⟩

end PaperLib.PerfectGraph
