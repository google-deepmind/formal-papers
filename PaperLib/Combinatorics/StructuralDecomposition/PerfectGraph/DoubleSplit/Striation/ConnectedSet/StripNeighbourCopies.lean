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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromTwist
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.StripNeighbourKnot
import Mathlib.Tactic.TypeStar

/-!
# A set with a strip attachment copies a rung

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `F` be a connected set off a striation. Suppose
every connected subset of `F` whose attachments are not local equals `F`, and the attachments of `F`
meet only one strip, `Sᵢ`. Suppose also that every vertex of some antirung `Q` has a neighbour in
`F`. This file shows that `F` is the vertex set of an odd path from `r` to `s`, and that on every
antistrip `r` and `s` have the same neighbours as the two ends `a` and `b` of a rung of `Sᵢ`. The
interior of the path has no neighbours on the antistrips. The previous step gives this on `Q` and
one other antirung at a time. Repeating it over all other antirungs gives the result, and the two
ends of the path keep their roles, since on `Q` only one of them copies `a`.

## Main results

* `oddPath_copying_rung_ends_of_strip_attachment`: the path copies the ends of a rung on all
  antistrips

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Propagates the two-end copying and interior anticompleteness of `R` from a base antirung `Qb`
to any antirung `Qk` of a different antistrip. -/
private theorem propagate_copy_rung_ends [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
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
    {i : Fin m} {P₀ R : List V} {a b u r s : V}
    (hP₀ : IsSRung Gx (S i) P₀) (hP₀ab : IsPathFrom Gx P₀ a b)
    (hab : a ∈ (S i).1 ∧ b ∈ (S i).2.2) (huP : u ∈ P₀) (huXF : ∃ f ∈ F, Gx.Adj u f)
    (hR : IsPathFrom Gx R r s) (hRset : {v : V | v ∈ R} = F)
    {jb k : Fin n} (hbk : jb ≠ k) {Qb Qk : List V}
    (hQb : IsSRung Gxᶜ (T jb) Qb) (hQk : IsSRung Gxᶜ (T k) Qk)
    (hQball : ∀ v ∈ Qb, ∃ f ∈ F, Gx.Adj v f)
    (hrb : ∀ w ∈ Qb, (Gx.Adj r w ↔ Gx.Adj a w))
    (hsb : ∀ w ∈ Qb, (Gx.Adj s w ↔ Gx.Adj b w))
    (hintb : ∀ v ∈ interior R, ∀ w ∈ Qb, ¬ Gx.Adj v w) :
    (∀ w ∈ Qk, (Gx.Adj r w ↔ Gx.Adj a w)) ∧ (∀ w ∈ Qk, (Gx.Adj s w ↔ Gx.Adj b w)) ∧
      (∀ v ∈ interior R, ∀ w ∈ Qk, ¬ Gx.Adj v w) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hparall, -⟩ := id hL
  have hFsplit : ∀ v ∈ F, v = r ∨ v = s ∨ v ∈ interior R := fun v hv => by
    by_cases h1 : v = r
    · exact Or.inl h1
    · by_cases h2 : v = s
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hR).mpr
          ⟨hRset.symm.subset hv, h1, h2⟩))
  obtain ⟨z, hzQ, z', hz'Q, haz, hbz, hbz', haz'⟩ :=
    exists_separating_pair_on_antirung (hparall i jb) hab.1 hab.2 hQb
  have uniqr : ∀ f ∈ F, Gx.Adj f z → f = r := fun f hf hadj => by
    rcases hFsplit f hf with h | h | h
    · exact h
    · exact absurd ((hsb z hzQ).mp (h ▸ hadj)) hbz
    · exact absurd hadj (hintb f h z hzQ)
  have uniqs : ∀ f ∈ F, Gx.Adj f z' → f = s := fun f hf hadj => by
    rcases hFsplit f hf with h | h | h
    · exact absurd ((hrb z' hz'Q).mp (h ▸ hadj)) haz'
    · exact h
    · exact absurd hadj (hintb f h z' hz'Q)
  obtain ⟨R₂, r₂, s₂, hR₂, -, hRset₂, hcr₂, hcs₂, hint₂⟩ :=
    oddPath_copying_rung_ends_on_two_antirungs hG hnoenl hnoover hnoovercompl hL hFsub hFconn
      hminEq hone hbk hP₀ hP₀ab huP huXF hQb hQk hQball
  have hr₂r : r₂ = r := uniqr r₂ (hRset₂.subset (mem_of_head?_eq_some hR₂.head?_eq))
    ((hcr₂ z (Or.inl hzQ)).mpr haz)
  have hs₂s : s₂ = s := uniqs s₂ (hRset₂.subset (mem_of_getLast?_eq_some hR₂.getLast?_eq))
    ((hcs₂ z' (Or.inl hz'Q)).mpr hbz')
  have hIeq : ∀ v : V, v ∈ interior R → v ∈ interior R₂ := fun v hv => by
    have hvne := (mem_interior_iff_of_pathFrom hR).mp hv
    exact (mem_interior_iff_of_pathFrom hR₂).mpr
      ⟨hRset₂.symm.subset (hRset.subset (interior_subset hv)),
        hr₂r.symm ▸ hvne.2.1, hs₂s.symm ▸ hvne.2.2⟩
  exact ⟨fun w hw => hr₂r ▸ hcr₂ w (Or.inr hw), fun w hw => hs₂s ▸ hcs₂ w (Or.inr hw),
    fun v hv w hw => hint₂ (hIeq v hv) (Or.inr hw)⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a striation. Let `F` be a connected
set off the striation such that every connected subset of `F` whose attachments are not local equals
`F`, and suppose the attachments of `F` meet at most one strip. Suppose they meet the strip `Sᵢ`,
and every vertex of some antirung is an attachment of `F`. Then `F` is the vertex set of an odd path
from `r` to `s`, and there are `a` in the first end set of `Sᵢ` and `b` in its last end set such
that on every antistrip `r` has the same neighbours as `a` and `s` has the same neighbours as `b`.
Also, the interior of the path has no neighbours on the antistrips. -/
theorem oddPath_copying_rung_ends_of_strip_attachment [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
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
    {i : Fin m} {j : Fin n} {Q : List V}
    (hi : (attachments Gx F (striationVertices S T) ∩ stripVertices (S i)).Nonempty)
    (hQ : IsSRung Gxᶜ (T j) Q)
    (hQall : ∀ v ∈ Q, v ∈ attachments Gx F (striationVertices S T)) :
    ∃ (R : List V) (r s a b : V), IsPathFrom Gx R r s ∧ Odd (pathLength R) ∧
      {v : V | v ∈ R} = F ∧ a ∈ (S i).1 ∧ b ∈ (S i).2.2 ∧
      (∀ (k : Fin n) (w : V), w ∈ stripVertices (T k) → (Gx.Adj r w ↔ Gx.Adj a w)) ∧
      (∀ (k : Fin n) (w : V), w ∈ stripVertices (T k) → (Gx.Adj s w ↔ Gx.Adj b w)) ∧
      (∀ k : Fin n,
        Gx.IsAntiCompleteBetween {v : V | v ∈ interior R} (stripVertices (T k))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hstrips, hantis, -, -, -, -, -, -, hn2, -, -, hparall, -⟩ := id hL
  have hQall' : ∀ v ∈ Q, ∃ f ∈ F, Gx.Adj v f := fun v hv => (hQall v hv).2
  obtain ⟨u, huX, huS⟩ := hi
  obtain ⟨P₀, hP₀, huP⟩ := IsStrip.exists_sRung_mem (hstrips i) huS
  obtain ⟨a, b, hP₀ab, -, -, -, -, -⟩ := id hP₀
  have hab : a ∈ (S i).1 ∧ b ∈ (S i).2.2 := mem_ends_of_isSRung hP₀ hP₀ab
  have huXF : ∃ f ∈ F, Gx.Adj u f := huX.2
  obtain ⟨j', hjj'⟩ : ∃ j' : Fin n, j ≠ j' := by
    by_cases hj : (j : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have : (j : ℕ) = 1 := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => hj (congrArg Fin.val h)⟩
  obtain ⟨Qb', hQb'⟩ := IsStrip.exists_sRung (hantis j' : IsStrip Gxᶜ (T j'))
  obtain ⟨R, r, s, hR, hodd, hRset, hcr, hcs, hint⟩ :=
    oddPath_copying_rung_ends_on_two_antirungs hG hnoenl hnoover hnoovercompl hL hFsub hFconn
      hminEq hone hjj' hP₀ hP₀ab huP huXF hQ hQb' hQall'
  have hrF : r ∈ F := hRset ▸ mem_of_head?_eq_some hR.head?_eq
  have hsF : s ∈ F := hRset ▸ mem_of_getLast?_eq_some hR.getLast?_eq
  have hQb'all : ∀ v ∈ Qb', ∃ f ∈ F, Gx.Adj v f := fun v hv =>
    (adj_or_adj_of_parallel_or_coParallel (hparall i j') hab.1 hab.2 v
      (mem_stripVertices_of_isSRung hQb' hv)).elim
      (fun h => ⟨r, hrF, ((hcr v (Or.inr hv)).mpr h).symm⟩)
      (fun h => ⟨s, hsF, ((hcs v (Or.inr hv)).mpr h).symm⟩)
  have hall : ∀ (k : Fin n) (Qk : List V), IsSRung Gxᶜ (T k) Qk →
      (∀ w ∈ Qk, (Gx.Adj r w ↔ Gx.Adj a w)) ∧ (∀ w ∈ Qk, (Gx.Adj s w ↔ Gx.Adj b w)) ∧
        (∀ v ∈ interior R, ∀ w ∈ Qk, ¬ Gx.Adj v w) := by
    intro k Qk hQk
    by_cases hkj : k = j
    · subst k
      exact propagate_copy_rung_ends hG hnoenl hnoover hnoovercompl hL hFsub hFconn hminEq hone
        hP₀ hP₀ab hab huP huXF hR hRset hjj'.symm hQb' hQk hQb'all
        (fun w hw => hcr w (Or.inr hw)) (fun w hw => hcs w (Or.inr hw))
        (fun _ hv _ hw => hint hv (Or.inr hw))
    · exact propagate_copy_rung_ends hG hnoenl hnoover hnoovercompl hL hFsub hFconn hminEq hone
        hP₀ hP₀ab hab huP huXF hR hRset (Ne.symm hkj) hQ hQk hQall'
        (fun w hw => hcr w (Or.inl hw)) (fun w hw => hcs w (Or.inl hw))
        (fun _ hv _ hw => hint hv (Or.inl hw))
  refine ⟨R, r, s, a, b, hR, hodd, hRset, hab.1, hab.2, ?_, ?_, ?_⟩
  · intro k w hw
    obtain ⟨Qk, hQk, hwQ⟩ := IsStrip.exists_sRung_mem (hantis k : IsStrip Gxᶜ (T k)) hw
    exact (hall k Qk hQk).1 w hwQ
  · intro k w hw
    obtain ⟨Qk, hQk, hwQ⟩ := IsStrip.exists_sRung_mem (hantis k : IsStrip Gxᶜ (T k)) hw
    exact (hall k Qk hQk).2.1 w hwQ
  · intro k v hv w hw
    obtain ⟨Qk, hQk, hwQ⟩ := IsStrip.exists_sRung_mem (hantis k : IsStrip Gxᶜ (T k)) hw
    exact (hall k Qk hQk).2.2 v hv w hwQ

end PaperLib.PerfectGraph
