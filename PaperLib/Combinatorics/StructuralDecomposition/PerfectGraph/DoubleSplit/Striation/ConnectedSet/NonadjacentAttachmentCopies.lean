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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedSet.NonadjacentAttachmentKnot
import Mathlib.Tactic.TypeStar

/-!
# Nonadjacent attachments give a path copying one rung end

Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `F` be a connected set off a striation. Suppose
every connected subset of `F` whose attachments are not local equals `F`, the attachments of `F`
meet only one strip `Sᵢ`, and no antirung lies inside them. Let `u` in `Sᵢ` and `w` in an antistrip
be nonadjacent attachments. This file shows that `F` is the vertex set of a path from `r` to `s`,
and that for some rung `P` from `a` to `b` of `Sᵢ` or of its reverse the following hold. On every
antistrip `r` has the same neighbours as `a`, and the rest of the path has no neighbours there. The
vertex `s` has a neighbour in `P` other than `a`, and the rest of the path has none. The previous
step gives this on two antirungs at a time. Repeating it over all antirungs gives the result, and
`r` and `s` cannot exchange roles, since `r` has a neighbour on the first antirung and `s` has none.

## Main results

* `path_copying_rung_end_of_nonadj_attachments`: the path copies one rung end on all antistrips

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Propagates the copying and anticompleteness of `R` from a base antirung `Qb` to any antirung
`Qk` of a different antistrip. -/
private theorem propagate_copy_rung_end [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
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
    {i : Fin m} {P₀ R : List V} {a₀ b₀ c r : V}
    (hP₀ : IsSRung Gx (S i) P₀) (hP₀ab : IsPathFrom Gx P₀ a₀ b₀)
    (hab₀ : a₀ ≠ b₀) (hcab : c = a₀ ∨ c = b₀) (hRset : {v : V | v ∈ R} = F)
    {jb k : Fin n} (hbk : jb ≠ k) {Qb Qk : List V}
    (hQb : IsSRung Gxᶜ (T jb) Qb) (hQk : IsSRung Gxᶜ (T k) Qk)
    (hrb : ∀ z ∈ Qb, (Gx.Adj r z ↔ Gx.Adj c z))
    (hantb : Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r}) {v : V | v ∈ Qb})
    (hpair : ∃ u' ∈ P₀, ∃ w' ∈ Qb, (∃ f ∈ F, Gx.Adj u' f) ∧ (∃ f ∈ F, Gx.Adj w' f) ∧
      ¬ Gx.Adj u' w') :
    (∀ z ∈ Qk, (Gx.Adj r z ↔ Gx.Adj c z)) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r}) {v : V | v ∈ Qk} := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hparall, -⟩ := id hL
  obtain ⟨u', hu'P, w', hw'Q, hu'X, hw'X, hu'w'⟩ := hpair
  have uniq : ∀ f ∈ F, ∀ z ∈ Qb, Gx.Adj f z → f = r := fun f hf z hz hadj => by
    by_contra hne; exact hantb ⟨hRset.symm ▸ hf, hne⟩ hz hadj
  obtain ⟨za, hzaQ, zb, hzbQ, ⟨haza, honlya⟩, ⟨hbzb, -⟩⟩ :=
    exists_rung_end_private_neighbours_on_antirung (hparall i jb) hP₀ hP₀ab hQb
  obtain ⟨c₂, R₂, r₂, s₂, hcab₂, hR₂, hRset₂, hcopy₂, hantic₂, -, -⟩ :=
    path_copying_rung_end_on_two_antirungs hG hnoenl hnoover hnoovercompl hL hFsub hFconn hminEq
      hone hanti hbk hP₀ hP₀ab hQb hQk hu'P hu'X hw'Q hw'X hu'w'
  have hr₂F : r₂ ∈ F := hRset₂ ▸ mem_of_head?_eq_some hR₂.head?_eq
  have hr₂r : r₂ = r := by
    rcases hcab₂ with h | h
    · exact uniq r₂ hr₂F za hzaQ ((hcopy₂ za (Or.inl hzaQ)).mpr (h ▸ haza))
    · exact uniq r₂ hr₂F zb hzbQ ((hcopy₂ zb (Or.inl hzbQ)).mpr (h ▸ hbzb))
  have hc₂c : c₂ = c := by
    have hza : Gx.Adj r za ↔ Gx.Adj c za := hrb za hzaQ
    have hza₂ : Gx.Adj r za ↔ Gx.Adj c₂ za := hr₂r ▸ hcopy₂ za (Or.inl hzaQ)
    have hnb : ¬ Gx.Adj b₀ za := honlya b₀ (mem_of_getLast?_eq_some hP₀ab.getLast?_eq) hab₀.symm
    rcases hcab with h | h <;> rcases hcab₂ with h2 | h2
    · rw [h, h2]
    · exact absurd (hza₂.mp (hza.mpr (h ▸ haza))) (h2 ▸ hnb)
    · exact absurd (hza.mp (hza₂.mpr (h2 ▸ haza))) (h ▸ hnb)
    · rw [h, h2]
  refine ⟨fun z hz => by rw [← hc₂c, ← hr₂r]; exact hcopy₂ z (Or.inr hz), fun v hv z hz => ?_⟩
  exact hantic₂ ⟨by rw [hRset₂, ← hRset]; exact hv.1, hr₂r.symm ▸ hv.2⟩ (Or.inr hz)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either, and let `(S, T)` be a striation. Let `F` be a connected
set off the striation such that every connected subset of `F` whose attachments are not local equals
`F`. Suppose the attachments of `F` meet at most one strip and every antirung has a vertex that is
not an attachment. Let `u` in `Sᵢ` and `w` in `Tⱼ` be nonadjacent attachments. Then there are a rung
`P` from `a` to `b` of `Sᵢ` or of its reverse, and a path `R` from `r` to `s` with vertex set `F`,
with these properties. On every antistrip `r` has the same neighbours as `a`, and `R` minus `r` has
no neighbours there. The vertex `s` has a neighbour in `P` other than `a`, and `R` minus `s` has no
neighbour in `P` other than `a`. -/
theorem path_copying_rung_end_of_nonadj_attachments [Finite V] {Gx : SimpleGraph V} {m n : ℕ}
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
    {i : Fin m} {j : Fin n} {u w : V}
    (huX : ∃ f ∈ F, Gx.Adj u f) (hwX : ∃ f ∈ F, Gx.Adj w f)
    (huS : u ∈ stripVertices (S i)) (hwT : w ∈ stripVertices (T j))
    (huw : ¬ Gx.Adj u w) :
    ∃ (S₀ : Set V × Set V × Set V) (P R : List V) (a b r s : V),
      (S₀ = S i ∨ S₀ = reverseStrip (S i)) ∧ IsSRung Gx S₀ P ∧
      IsPathFrom Gx P a b ∧ IsPathFrom Gx R r s ∧ {v : V | v ∈ R} = F ∧
      (∃ v ∈ ({v : V | v ∈ P} \ {a} : Set V), Gx.Adj s v) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {s}) ({v : V | v ∈ P} \ {a}) ∧
      (∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) → (Gx.Adj r z ↔ Gx.Adj a z)) ∧
      (∀ k : Fin n, Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r}) (stripVertices (T k))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hstrips, hantis, -, -, -, -, -, -, hn2, -, -, hparall, -⟩ := id hL
  obtain ⟨P₀, hP₀, huP⟩ := IsStrip.exists_sRung_mem (hstrips i) huS
  obtain ⟨Q₀, hQ₀, hwQ⟩ := IsStrip.exists_sRung_mem (hantis j : IsStrip Gxᶜ (T j)) hwT
  obtain ⟨a₀, b₀, hP₀ab, -, -, -, -, -⟩ := id hP₀
  have hends := mem_ends_of_isSRung hP₀ hP₀ab
  have hab₀ : a₀ ≠ b₀ := fun h =>
    Set.disjoint_left.mp (strip_ends_disjoint (hstrips i)) hends.1 (h ▸ hends.2)
  obtain ⟨j', hjj'⟩ : ∃ j' : Fin n, j ≠ j' := by
    by_cases hj : (j : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have : (j : ℕ) = 1 := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => hj (congrArg Fin.val h)⟩
  obtain ⟨Q₁, hQ₁⟩ := IsStrip.exists_sRung (hantis j' : IsStrip Gxᶜ (T j'))
  obtain ⟨c, R, r, s, hcab, hR, hRset, hcopy, hantic, hwit, hantic2⟩ :=
    path_copying_rung_end_on_two_antirungs hG hnoenl hnoover hnoovercompl hL hFsub hFconn
      hminEq hone hanti hjj' hP₀ hP₀ab hQ₀ hQ₁ huP huX hwQ hwX huw
  have hrF : r ∈ F := hRset ▸ mem_of_head?_eq_some hR.head?_eq
  have hsF : s ∈ F := hRset ▸ mem_of_getLast?_eq_some hR.getLast?_eq
  obtain ⟨p, ⟨hpP, hpc⟩, hsp⟩ := hwit
  have hpair₁ : ∃ u' ∈ P₀, ∃ w' ∈ Q₁, (∃ f ∈ F, Gx.Adj u' f) ∧ (∃ f ∈ F, Gx.Adj w' f) ∧
      ¬ Gx.Adj u' w' := by
    obtain ⟨za, hzaQ, zb, hzbQ, ⟨haza, honlya⟩, ⟨hbzb, honlyb⟩⟩ :=
      exists_rung_end_private_neighbours_on_antirung (hparall i j') hP₀ hP₀ab hQ₁
    rcases hcab with h | h
    · exact ⟨p, hpP, za, hzaQ, ⟨s, hsF, hsp.symm⟩,
        ⟨r, hrF, ((hcopy za (Or.inr hzaQ)).mpr (h ▸ haza)).symm⟩,
        fun hadj => honlya p hpP (h ▸ hpc) hadj⟩
    · exact ⟨p, hpP, zb, hzbQ, ⟨s, hsF, hsp.symm⟩,
        ⟨r, hrF, ((hcopy zb (Or.inr hzbQ)).mpr (h ▸ hbzb)).symm⟩,
        fun hadj => honlyb p hpP (h ▸ hpc) hadj⟩
  have hall : ∀ (k : Fin n) (Qk : List V), IsSRung Gxᶜ (T k) Qk →
      (∀ z ∈ Qk, (Gx.Adj r z ↔ Gx.Adj c z)) ∧
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r}) {v : V | v ∈ Qk} := by
    intro k Qk hQk
    by_cases hkj : k = j
    · subst k
      exact propagate_copy_rung_end hG hnoenl hnoover hnoovercompl hL hFsub hFconn hminEq hone hanti
        hP₀ hP₀ab hab₀ hcab hRset hjj'.symm hQ₁ hQk (fun z hz => hcopy z (Or.inr hz))
        (fun _ hv _ hz => hantic hv (Or.inr hz)) hpair₁
    · exact propagate_copy_rung_end hG hnoenl hnoover hnoovercompl hL hFsub hFconn hminEq hone hanti
        hP₀ hP₀ab hab₀ hcab hRset (Ne.symm hkj) hQ₀ hQk (fun z hz => hcopy z (Or.inl hz))
        (fun _ hv _ hz => hantic hv (Or.inl hz)) ⟨u, huP, w, hwQ, huX, hwX, huw⟩
  have hcopyT : ∀ (k : Fin n) (z : V), z ∈ stripVertices (T k) → (Gx.Adj r z ↔ Gx.Adj c z) := by
    intro k z hz
    obtain ⟨Qk, hQk, hzQ⟩ := IsStrip.exists_sRung_mem (hantis k : IsStrip Gxᶜ (T k)) hz
    exact (hall k Qk hQk).1 z hzQ
  have hantiT : ∀ k : Fin n,
      Gx.IsAntiCompleteBetween ({v : V | v ∈ R} \ {r}) (stripVertices (T k)) := by
    intro k v hv z hz
    obtain ⟨Qk, hQk, hzQ⟩ := IsStrip.exists_sRung_mem (hantis k : IsStrip Gxᶜ (T k)) hz
    exact (hall k Qk hQk).2 hv hzQ
  rcases hcab with h | h
  · subst c
    exact ⟨S i, P₀, R, a₀, b₀, r, s, Or.inl rfl, hP₀, hP₀ab, hR, hRset,
      ⟨p, ⟨hpP, hpc⟩, hsp⟩, hantic2, hcopyT, hantiT⟩
  · subst c
    have hPrev : ({v : V | v ∈ P₀.reverse} : Set V) = {v : V | v ∈ P₀} := by
      ext z; exact List.mem_reverse
    exact ⟨reverseStrip (S i), P₀.reverse, R, b₀, a₀, r, s, Or.inr rfl,
      isSRung_reverse hP₀, isPathFrom_reverse hP₀ab, hR, hRset,
      hPrev.symm ▸ ⟨p, ⟨hpP, hpc⟩, hsp⟩, hPrev.symm ▸ hantic2, hcopyT, hantiT⟩

end PaperLib.PerfectGraph
