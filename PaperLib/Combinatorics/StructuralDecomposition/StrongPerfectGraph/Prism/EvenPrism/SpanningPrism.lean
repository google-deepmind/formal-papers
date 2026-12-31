/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.TypeStar

/-!
# Prisms that cover the graph

Suppose that the three paths of a prism have even length and cover all vertices of the graph. If
each path has length two, then the graph has nine vertices. Otherwise some path has length at least
four. Its first four vertices form a path of length three, and this path and the rest of the graph
form a proper 2-join.

## Main results

* `IsPrism.isNineVertexEvenPrism_or_admitsProper2Join`: a graph covered by an even prism has nine
  vertices or admits a proper 2-join

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {i : Fin 3}

/-- If the paths of a prism cover the graph and one of them has at least five vertices, then the
first four vertices of this path are one side of a proper 2-join. -/
private theorem admitsProper2Join_of_long (h : IsPrism G a b R) (hcover : ∀ v, ∃ i, v ∈ R i)
    (hi : 5 ≤ (R i).length) : AdmitsProper2Join G := by
  -- divide the path `R i` into the path `p` with four vertices and the rest `q`
  obtain ⟨p, q, x, y, hpq, hlen, hp, hq⟩ : ∃ p q x y, R i = p ++ q ∧ p.length = 4 ∧
      IsPathFrom G p (a i) x ∧ IsPathFrom G q y (b i) :=
    ⟨(R i).take 4, (R i).drop 4, _, _, (List.take_append_drop 4 _).symm,
      by rw [List.length_take]; omega, (h.isPathFrom i).take_succ (k := 3) (by omega),
      (h.isPathFrom i).drop (by omega)⟩
  have hnd : (p ++ q).Nodup := hpq ▸ (h.isPathFrom i).nodup
  have hdisj : ∀ z ∈ p, z ∉ q := fun z hz hz' => (List.nodup_append.mp hnd).2.2 z hz z hz' rfl
  have hpR : ∀ z ∈ p, z ∈ R i := fun z hz => hpq ▸ List.mem_append_left _ hz
  have hqR : ∀ z ∈ q, z ∈ R i := fun z hz => hpq ▸ List.mem_append_right _ hz
  obtain ⟨hap, hxp⟩ := hp.ends_mem
  obtain ⟨hyq, hbq⟩ := hq.ends_mem
  have hother : ∀ {j z}, j ≠ i → z ∈ R j → z ∉ p := fun hj hz hz' => h.disjoint hj hz (hpR _ hz')
  have hbX : b i ∈ {v | v ∈ p}ᶜ := fun hb => hdisj _ hb hbq
  -- one side is `p` with the ends `a i` and `x`. The other side is the rest, with the other `a j`
  -- and `y`
  refine ⟨{v | v ∈ p}, {a i}, {x}, {v | v ∈ p}ᶜ, a '' {i}ᶜ, {y}, isCompl_compl, ?_, ?_,
    fun u hu v hv => ?_⟩
  · -- the first side is a path with four vertices
    refine .of_connectedSet hp.isPathList.connectedSet_setOf_mem
      (Set.singleton_subset_iff.mpr hap) (Set.singleton_subset_iff.mpr hxp)
      (Set.singleton_nonempty _) (Set.singleton_nonempty _) (Set.disjoint_singleton.mpr ?_)
      fun _ _ _ _ r hr hrp => ?_
    · rintro rfl
      have := congrArg List.length hp.eq_singleton_of_self
      simp [hlen] at this
    · have := ((List.perm_ext_iff_of_nodup hr.nodup hp.nodup).mpr (Set.ext_iff.mp hrp)).length_eq
      rw [pathLength, this, hlen]
      decide
  · -- the second side is connected, because every path leads to `b i` outside `p`
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
    refine .of_connectedSet (connectedSet_of_reachableIn (b := b i) fun v hv => ?_) ?_
      (Set.singleton_subset_iff.mpr fun hy => hdisj _ hy hyq) ⟨a j, j, hj, rfl⟩
      (Set.singleton_nonempty _) (Set.disjoint_singleton_right.mpr ?_) fun _ _ he _ _ _ _ => ?_
    · obtain ⟨l, hl⟩ := hcover v
      by_cases hli : l = i
      · subst hli
        rw [hpq] at hl
        exact hq.isPathList.connectedSet_setOf_mem.reachableIn
          (fun z hz hz' => hdisj z hz' hz) ((List.mem_append.mp hl).resolve_left hv) hbq
      · exact ((h.isPathFrom l).isPathList.connectedSet_setOf_mem.reachableIn
          (fun z hz => hother hli hz) hl (h.b_mem l)).trans
            (.of_adj (hother hli (h.b_mem l)) hbX (h.adj_b hli))
    · rintro _ ⟨l, hl, rfl⟩
      exact hother hl (h.a_mem l)
    · rintro ⟨l, hl, rfl⟩
      exact h.disjoint hl (h.a_mem l) (hqR _ hyq)
    · -- the set of the other `a j` has two elements
      have hall : ∀ l ≠ i, a l = _ := fun l hl => (Set.ext_iff.mp he (a l)).mp ⟨l, hl, rfl⟩
      exact absurd ((hall k hki).trans (hall j hj).symm) (h.adj_a hkj).ne
  · -- the only edges between the sides join `a i` to the other `a j`, and `x` to `y`
    obtain ⟨l, hl⟩ := hcover v
    by_cases hli : l = i
    · subst hli
      rw [hpq] at hl
      rw [IsPathList.adj_iff_of_append (hpq ▸ (h.isPathFrom l).isPathList) hp hq hu
        ((List.mem_append.mp hl).resolve_left hv)]
      refine ⟨Or.inr, fun hc => hc.resolve_left ?_⟩
      rintro ⟨-, j, hj, rfl⟩
      exact h.disjoint hj (h.a_mem j) (hpq ▸ hl)
    · rw [h.adj_iff (Ne.symm hli) (hpR u hu) hl]
      refine or_congr (and_congr Iff.rfl ⟨fun he => ⟨l, hli, he.symm⟩, ?_⟩) (iff_of_false ?_ ?_)
      · rintro ⟨j, -, rfl⟩
        rw [h.eq_of_mem (h.a_mem j) hl]
      · rintro ⟨rfl, -⟩
        exact hbX hu
      · rintro ⟨-, rfl⟩
        exact h.disjoint hli hl (hqR _ hyq)

/-- Suppose that the paths of a prism have even length and cover the graph. Then the graph is an
even prism with nine vertices or admits a proper 2-join. -/
theorem IsPrism.isNineVertexEvenPrism_or_admitsProper2Join [Finite V] (h : IsPrism G a b R)
    (hodd : ∀ i, Odd (R i).length) (hcover : ∀ v, ∃ i, v ∈ R i) :
    IsNineVertexEvenPrism G ∨ AdmitsProper2Join G := by
  classical
  refine or_iff_not_imp_right.mpr fun hno => ?_
  have hlen : ∀ i, (R i).length = 3 := fun i => by
    have h5 : ¬ 5 ≤ (R i).length := fun hi => hno (admitsProper2Join_of_long h hcover hi)
    have h2 := h.two_le_length i
    have := Nat.odd_iff.mp (hodd i)
    omega
  have heven : ∀ i, Even (pathLength (R i)) := fun i => by
    rw [pathLength, hlen]
    decide
  refine ⟨⟨a, b, R, ⟨h, heven⟩, hcover⟩, ?_⟩
  have := Fintype.ofFinite V
  choose c hc using hcover
  have hfib : ∀ i, ({v | c v = i} : Finset V).card = 3 := fun i => by
    refine Eq.trans (congrArg _ (Finset.ext fun v => ?_))
      ((List.toFinset_card_of_nodup (h.isPathFrom i).nodup).trans (hlen i))
    simpa using ⟨fun he => he ▸ hc v, fun hv => h.eq_of_mem (hc v) hv⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (by simp)]
  simp [hfib]

end PaperLib.PerfectGraph
