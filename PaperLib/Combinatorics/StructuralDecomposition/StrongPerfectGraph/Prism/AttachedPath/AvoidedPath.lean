/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.InteriorAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.K4Appearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.NonlocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungReplacement
import Mathlib.Tactic.TypeStar

/-!
# Attachments that avoid one path of a prism

Let `G` be a Berge graph with no nondegenerate appearance of `K₄`. Let `F` be a connected set
outside a prism that sees no vertex of the path `R m`, but whose attachments are not local. If the
prism is even, suppose also that `F` has no major vertex. Then `F` has at least two vertices, and
its attachments are exactly the four ends of the other two paths.

No attachment is an inner vertex of a path. Otherwise some vertex of `F` would see an end of `R m`
by the theorem on interior attachments. The theorem on nonlocal attachments shows that all four ends
are attachments. A single vertex that sees all four ends would be major. Such a vertex closes a hole
with `R m`, so the prism is even, and then there is no major vertex by assumption.

## Main results

* `IsPrism.nontrivial_and_adj_iff_of_not_adj`: the attachments are the four ends
* `IsPrism.exists_adj_or_adj_ends`: if the graph has no appearance of `K₄` and no even prism, then a
  set that is attached to two paths sees the third path or all four ends of the two paths

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {F : Set V}
  {m : Fin 3}

namespace IsPrism

/-- If a major vertex sees no vertex of the path `R m`, then the prism is even. The major vertex is
not on the prism. It sees `a i` and `b j` for the two indices `i, j` different from `m`, and closes
a hole with `R m`. -/
private theorem even_pathLength_of_major (h : IsPrism G a b R) (hG : IsBerge G) {v : V}
    (hv : MajorForPrism G a b v) (hno : ∀ y ∈ R m, ¬ G.Adj v y) (l : Fin 3) :
    Even (pathLength (R l)) := by
  have hvR := h.notMem_of_majorForPrism hv
  obtain ⟨i, j, hij, him, hjm⟩ := (by decide : ∀ m : Fin 3, ∃ i j, i ≠ j ∧ i ≠ m ∧ j ≠ m) m
  have hva : G.Adj v (a i) := (mem_or_mem_of_nontrivial hv.1 him).resolve_right
    (hno _ (h.a_mem m))
  have hvb : G.Adj v (b j) := (mem_or_mem_of_nontrivial hv.2 hjm).resolve_right
    (hno _ (h.b_mem m))
  have hp : IsPathFrom G [a i, v, b j] (a i) (b j) :=
    ⟨isPathList_of_two_edges (h.a_ne_b i j) hva.symm hvb
      fun hadj => h.ne i (h.eq_b_of_adj hij (h.a_mem i) hadj), rfl, rfl⟩
  have key := even_length_add_of_ends_joined hG hp (h.isPathFrom m) (fun z hz => ?_)
    (fun z hz y hy => ?_) (by
      have := h.two_le_length m
      simp only [List.length_cons, List.length_nil]
      omega)
  · have hl := h.even_length_iff hG m l
    have := h.two_le_length l
    simp only [List.length_cons, List.length_nil, Nat.even_iff] at key hl
    rw [pathLength, Nat.even_iff]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    exacts [h.disjoint him (h.a_mem i), hvR m, h.disjoint hjm (h.b_mem j)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · rw [h.adj_iff him (h.a_mem i) hy]
      simp [h.ne i, h.a_ne_b i j]
    · refine iff_of_false (hno y hy) ?_
      rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
      exacts [hvR i (h.a_mem i), hvR j (h.b_mem j)]
    · rw [h.adj_iff hjm (h.b_mem j) hy]
      simp [(h.ne j).symm, (h.a_ne_b i j).symm]

/-- Suppose `G` is a Berge graph without a nondegenerate appearance of `K₄`. Let `F` be a connected
set outside a prism, with no major vertex if the prism is even. Suppose two nonadjacent vertices on
different paths of the prism have neighbours in `F`, but no vertex of `R m` has one. Then `F` has at
least two vertices, and the vertices of the prism with a neighbour in `F` are the ends of the two
paths other than `R m`. This is statement 10.4 of Chudnovsky, Robertson, Seymour and Thomas (2006).
Two such vertices exist exactly when the set of attachments is not local. -/
theorem nontrivial_and_adj_iff_of_not_adj (h : IsPrism G a b R) (hG : IsBerge G)
    (hK4 : NoNondegenerateK4Appearance G) (hFR : ∀ z ∈ F, ∀ l, z ∉ R l) (hF : ConnectedSet G F)
    (hmaj : (∀ l, Even (pathLength (R l))) → ∀ v ∈ F, ¬ MajorForPrism G a b v)
    (hno : ∀ z ∈ F, ∀ y ∈ R m, ¬ G.Adj z y) {i j : Fin 3} (hij : i ≠ j) {x y : V} (hx : x ∈ R i)
    (hfx : ∃ z ∈ F, G.Adj z x) (hy : y ∈ R j) (hfy : ∃ z ∈ F, G.Adj z y) (hxy : ¬ G.Adj x y) :
    F.Nontrivial ∧ ∀ l, l ≠ m → ∀ y ∈ R l, (∃ z ∈ F, G.Adj z y) ↔ y = a l ∨ y = b l := by
  have hmaj' : ∀ v ∈ F, ¬ MajorForPrism G a b v := fun v hv hvm =>
    hmaj (h.even_pathLength_of_major hG hvm (hno v hv)) v hv hvm
  -- no inner vertex of a path is an attachment
  have hends : ∀ l, l ≠ m → ∀ y ∈ R l, (∃ z ∈ F, G.Adj z y) → y = a l ∨ y = b l := by
    intro l hl u hu hfu
    by_contra! hne
    have hother : ∃ k, k ≠ l ∧ ∃ y ∈ R k, ∃ z ∈ F, G.Adj z y := by
      by_cases hil : i = l
      exacts [⟨j, hil ▸ hij.symm, y, hy, hfy⟩, ⟨i, hil, x, hx, hfx⟩]
    obtain ⟨f, s, t, hf, hfF, hout⟩ := exists_joinsTriangleToRung_of_interior hG hK4 h hFR hF hmaj'
      ((h.isPathFrom l).mem_interior_iff.mpr ⟨hu, hne⟩) hfu hother
    have hs := hfF s hf.ends_mem.1
    exact hout.elim (fun hout => hno s hs _ (h.a_mem m) (hout.adj hl.symm))
      fun hout => hno s hs _ (h.b_mem m) (hout.adj hl.symm)
  -- all four ends are attachments
  have hall : ∀ l, l ≠ m → (∃ z ∈ F, G.Adj z (a l)) ∧ ∃ z ∈ F, G.Adj z (b l) := by
    intro l hl
    obtain ⟨f, s, t, hf, hfF, hout⟩ := exists_attached_path hG h hFR hF hmaj'
      (h.not_localForPrism hij hx hfx hy hfy hxy)
    obtain ⟨hs, ht⟩ := hf.ends_mem
    have hsm := hno s (hfF s hs)
    rcases hout with hout | ⟨-, I, hI, hadj⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨i', j', hij', ⟨-, hsa, hsb⟩, -, hta, htb⟩ := hout.exists_adj_ends hG hK4
        ⟨h, hf, fun z hz => hFR z (hfF z hz)⟩
      have hi' : i' ≠ m := fun he => hsm _ (h.a_mem m) (he ▸ hsa)
      have hj' : j' ≠ m := fun he => hno t (hfF t ht) _ (h.a_mem m) (he ▸ hta)
      obtain rfl | rfl : l = i' ∨ l = j' := by omega
      exacts [⟨⟨s, hfF s hs, hsa⟩, s, hfF s hs, hsb⟩, ⟨⟨t, hfF t ht, hta⟩, t, hfF t ht, htb⟩]
    · have hmI : m ∉ I := fun hmI => hsm _ (h.a_mem m)
        ((hadj s hs m _ (h.a_mem m)).mpr ⟨hmI, Or.inl ⟨rfl, rfl⟩⟩)
      have hlI : l ∈ I := by
        obtain ⟨i', hi', j', hj', hij'⟩ := hI
        have hi'm : i' ≠ m := fun he => hmI (he ▸ hi')
        have hj'm : j' ≠ m := fun he => hmI (he ▸ hj')
        obtain rfl | rfl : l = i' ∨ l = j' := by omega
        exacts [hi', hj']
      exact ⟨⟨s, hfF s hs, (hadj s hs l _ (h.a_mem l)).mpr ⟨hlI, Or.inl ⟨rfl, rfl⟩⟩⟩, t, hfF t ht,
        (hadj t ht l _ (h.b_mem l)).mpr ⟨hlI, Or.inr ⟨rfl, rfl⟩⟩⟩
    all_goals
      obtain ⟨y, hy, -, hty⟩ := hk.exists_adj
      by_cases hkm : m = k
      · exact absurd hty (hno t (hfF t ht) y (hkm ▸ hy))
    exacts [absurd (hk.adj hkm) (hsm _ (h.a_mem m)), absurd (hk.adj hkm) (hsm _ (h.b_mem m))]
  refine ⟨?_, fun l hl y hy => ⟨hends l hl y hy, ?_⟩⟩
  · -- a single vertex would see all four ends, so it would be major
    by_contra hnt
    rw [Set.not_nontrivial_iff] at hnt
    obtain ⟨i, j, hij, him, hjm⟩ := (by decide : ∀ m : Fin 3, ∃ i j, i ≠ j ∧ i ≠ m ∧ j ≠ m) m
    obtain ⟨⟨z, hz, hzi⟩, z', hz', hzi'⟩ := hall i him
    obtain ⟨⟨w, hw, hwj⟩, w', hw', hwj'⟩ := hall j hjm
    exact hmaj' z hz ⟨⟨i, hzi, j, hnt hw hz ▸ hwj, hij⟩, i, hnt hz' hz ▸ hzi', j,
      hnt hw' hz ▸ hwj', hij⟩
  · rintro (rfl | rfl)
    exacts [(hall l hl).1, (hall l hl).2]

/-- In a Berge graph with no appearance of `K₄` and no even prism, let `F` be a connected set
outside a prism. Suppose `F` has a neighbour on `R i` other than `a i` and a neighbour on `R j`
other than `b j`, for `i ≠ j`. Then `F` has a neighbour on the third path, or it has at least two
vertices and sees all ends of `R i` and `R j`. -/
theorem exists_adj_or_adj_ends (h : IsPrism G a b R) (hG : EvenPrismFree G)
    (hFR : ∀ z ∈ F, ∀ l, z ∉ R l) (hF : ConnectedSet G F) {i j : Fin 3} (hij : i ≠ j)
    (hi : ∃ z ∈ F, ∃ y ∈ R i, y ≠ a i ∧ G.Adj z y) (hj : ∃ z ∈ F, ∃ y ∈ R j, y ≠ b j ∧ G.Adj z y) :
    (∃ z ∈ F, ∃ y ∈ R m, G.Adj z y) ∨
      F.Nontrivial ∧ ∀ l, l ≠ m → (∃ z ∈ F, G.Adj z (a l)) ∧ ∃ z ∈ F, G.Adj z (b l) := by
  refine or_iff_not_imp_left.mpr fun hno => ?_
  push Not at hno
  obtain ⟨z, hz, x, hx, hxa, hzx⟩ := hi
  obtain ⟨w, hw, y, hy, hyb, hwy⟩ := hj
  obtain ⟨h2, hadj⟩ := h.nontrivial_and_adj_iff_of_not_adj hG.isBerge
    (noNondegenerateK4Appearance_of_not_appears hG.not_appears) hFR hF
    (fun hev => absurd ⟨a, b, R, h, hev⟩ hG.not_isEvenPrism) hno hij hx
    ⟨z, hz, hzx⟩ hy ⟨w, hw, hwy⟩
    fun hxy => ((h.adj_iff hij hx hy).mp hxy).elim (hxa ·.1) (hyb ·.2)
  exact ⟨h2, fun l hl => ⟨(hadj l hl _ (h.a_mem l)).mpr (Or.inl rfl),
    (hadj l hl _ (h.b_mem l)).mpr (Or.inr rfl)⟩⟩

end IsPrism

end PaperLib.PerfectGraph
