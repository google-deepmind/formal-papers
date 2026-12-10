/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.PathOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.K4AppearanceOfPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Attachments on two paths

Suppose the attachments of `f` minus its first end lie on the second path of the prism, and those of
`f` minus its last end lie on the first path. This case follows the single vertex case, with the
vertex replaced by the whole path and the triangle linking lemma used in its path form.

## Main results

* `prismPathOutcome_of_two_paths`: the outcome in this case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Slice exclusions and glued prism paths -/

omit [Fintype V] [DecidableEq V] in
/-- The last vertex of an induced path does not lie in a proper initial segment. -/
private theorem notMem_take_succ_last {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {k : ℕ} (hk : k + 1 < p.length) :
    w ∉ p.take (k + 1) := by
  obtain ⟨⟨-, hnd, -⟩, -, hlast?⟩ := hp
  have hlast : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hlast? (by omega)
  intro hmem
  obtain ⟨t, ht, htk, hte⟩ := mem_take_succ_iff_exists_getElem.mp hmem
  have heq : t = p.length - 1 := hnd.getElem_inj_iff.mp (by rw [hte, hlast])
  omega

omit [Fintype V] [DecidableEq V] in
/-- If `p[k] ≠ w` on an induced path ending at `w`, then `w` does not lie in `p.take (k + 1)`. -/
private theorem notMem_take_succ_last_of_ne {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {k : ℕ} (hk : k < p.length) (hne : p[k]'hk ≠ w) :
    w ∉ p.take (k + 1) := by
  obtain ⟨⟨-, hnd, -⟩, -, hlast?⟩ := hp
  have hlast : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hlast? (by omega)
  intro hmem
  obtain ⟨t, ht, htk, hte⟩ := mem_take_succ_iff_exists_getElem.mp hmem
  have heq : t = p.length - 1 := hnd.getElem_inj_iff.mp (by rw [hte, hlast])
  exact hne ((hnd.getElem_inj_iff.mpr (by omega : k = t)).trans hte)

omit [Fintype V] [DecidableEq V] in
/-- The first vertex of an induced path does not lie in a nonempty proper suffix. -/
private theorem notMem_drop_head {G : SimpleGraph V} {p : List V} {u w : V}
    (hp : IsPathFrom G p u w) {k : ℕ} (hk : 0 < k) : u ∉ p.drop k := by
  obtain ⟨hpl, hhead?, -⟩ := hp
  have hpos : 0 < p.length := path_length_pos hpl
  obtain ⟨-, hnd, -⟩ := hpl
  have hfirst : p[0]'hpos = u := getElem_zero_of_head? hhead? hpos
  intro hmem
  obtain ⟨s, hs, hse⟩ := mem_drop_iff_exists_getElem.mp hmem
  have heq : k + s = 0 := hnd.getElem_inj_iff.mp (by rw [hse, hfirst])
  omega

omit [Fintype V] [DecidableEq V] in
/-- In a list without duplicates, `p.take (k + 1)` and `p.drop k'` are disjoint when `k < k'`. -/
private theorem disjoint_take_succ_drop {p : List V} (hnd : p.Nodup) {k k' : ℕ} (hlt : k < k') :
    ∀ y ∈ p.take (k + 1), y ∉ p.drop k' := by
  intro y hy hy'
  obtain ⟨t, ht, htk, hte⟩ := mem_take_succ_iff_exists_getElem.mp hy
  obtain ⟨s, hs, hse⟩ := mem_drop_iff_exists_getElem.mp hy'
  have heq : t = k' + s := hnd.getElem_inj_iff.mp (by rw [hte, hse])
  omega

omit [DecidableEq V] [Fintype V] in
/-- Gluing a proper suffix of `R 0` to `(R 2).reverse` in a prism gives an induced path to `a 2`. -/
private theorem glue_drop_reverse_prism [Finite V] {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    {k' : ℕ} (hk' : k' < (R 0).length) (hpos : 0 < k') :
    IsPathFrom G ((R 0).drop k' ++ (R 2).reverse) ((R 0)[k']'hk') (a 2) := by
  obtain ⟨-, -, -, hp, hedge⟩ := formPrism_family.mp hprism
  have ha0nd : a 0 ∉ (R 0).drop k' := notMem_drop_head (hp 0) hpos
  refine glue_path (isPathFrom_drop (hp 0) hk') (isPathFrom_reverse (hp 2)) ?_ ?_
  · intro x hx hx2
    rw [List.mem_reverse] at hx2
    exact FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 2)
      (List.mem_of_mem_drop hx) hx2
  · intro x hx y hy
    rw [List.mem_reverse] at hy
    rw [hedge 0 2 (by decide) x (List.mem_of_mem_drop hx) y hy]
    exact ⟨fun h => h.elim (fun h1 => absurd (h1.1 ▸ hx) ha0nd) id, Or.inr⟩

omit [DecidableEq V] [Fintype V] in
/-- In a prism, `(R 0).drop (j0 + 2) ++ (R 2).reverse` is an induced path ending at `a 2` that
contains a neighbour of `(R 0)[j0 + 1]`. -/
private theorem drop_append_reverse_path_and_nbr [Finite V] {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    {j0 : ℕ} (hk0 : j0 + 1 < (R 0).length) :
    IsPathList G ((R 0).drop (j0 + 2) ++ (R 2).reverse) ∧
      ((R 0).drop (j0 + 2) ++ (R 2).reverse).getLast? = some (a 2) ∧
      (∃ x ∈ (R 0).drop (j0 + 2) ++ (R 2).reverse, G.Adj ((R 0)[j0 + 1]'hk0) x) := by
  obtain ⟨-, hBtri, -, hp, -⟩ := formPrism_family.mp hprism
  have hlen2 := FormPrism.two_le_length hprism
  obtain ⟨⟨-, hnd0, -⟩, -, hlast0?⟩ := hp 0
  have hlast0 : (R 0)[(R 0).length - 1]'(by have := hlen2 0; omega) = b 0 :=
    getElem_last_of_getLast? hlast0? (by have := hlen2 0; omega)
  by_cases hlt : j0 + 2 < (R 0).length
  · have hg := glue_drop_reverse_prism hprism hlt (by omega)
    refine ⟨hg.1, hg.2.2, ⟨(R 0)[j0 + 2]'hlt, ?_, path_adj_succ (hp 0).1 hlt⟩⟩
    rw [List.mem_append]
    exact Or.inl (mem_drop_iff_exists_getElem.mpr ⟨0, by omega, by congr 1⟩)
  · have hnil : (R 0).drop (j0 + 2) = [] := List.drop_eq_nil_of_le (by omega)
    have hb0 : (R 0)[j0 + 1]'hk0 = b 0 :=
      (hnd0.getElem_inj_iff.mpr (by omega : j0 + 1 = (R 0).length - 1)).trans hlast0
    rw [hnil, List.nil_append]
    refine ⟨(isPathFrom_reverse (hp 2)).1, (isPathFrom_reverse (hp 2)).2.2, ⟨b 2, ?_, ?_⟩⟩
    · rw [List.mem_reverse]
      exact mem_of_getLast?_eq_some (hp 2).2.2
    · rw [hb0]
      exact hBtri 0 2 (by decide)

/-! ### Linking arguments for a path with attachments on two prism paths -/

omit [DecidableEq V] [Fintype V] in
/-- Cross-edge conditions for linking `f₁` onto the triangle `a` when `f₁` has two nonadjacent
neighbours on `R 0`. -/
private theorem link_nonadjacent_path_cross_edges {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hnoTail : ∀ x ∈ f.drop 1, ∀ (i : Fin 3) (y : V), y ∈ R i → i ≠ 1 → ¬ G.Adj x y)
    {k0 k0' k1 : ℕ} (hk0' : k0' < (R 0).length) (hk1 : k1 < (R 1).length)
    (hgap : k0 + 1 < k0') (hb1 : (R 1)[k1]'hk1 ≠ b 1) :
    (∀ x ∈ (R 0).take (k0 + 1), ∀ y ∈ f.drop 1 ++ ((R 1).take (k1 + 1)).reverse,
      G.Adj x y → x = a 0 ∧ y = a 1) ∧
    (∀ x ∈ (R 0).take (k0 + 1), ∀ y ∈ (R 0).drop k0' ++ (R 2).reverse,
      G.Adj x y → x = a 0 ∧ y = a 2) ∧
    (∀ x ∈ f.drop 1 ++ ((R 1).take (k1 + 1)).reverse, ∀ y ∈ (R 0).drop k0' ++ (R 2).reverse,
      G.Adj x y → x = a 1 ∧ y = a 2) := by
  obtain ⟨-, -, -, hp, hedge⟩ := formPrism_family.mp hprism
  have ha0nd : a 0 ∉ (R 0).drop k0' := notMem_drop_head (hp 0) (by omega)
  have hb0nt : b 0 ∉ (R 0).take (k0 + 1) := notMem_take_succ_last (hp 0) (by omega)
  have hb1nt : b 1 ∉ (R 1).take (k1 + 1) := notMem_take_succ_last_of_ne (hp 1) hk1 hb1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hadj
    rw [List.mem_append, List.mem_reverse] at hy
    rcases hy with h | h
    · exact absurd hadj.symm (hnoTail y h 0 x (List.mem_of_mem_take hx) (by decide))
    · rcases (hedge 0 1 (by decide) x (List.mem_of_mem_take hx) y
        (List.mem_of_mem_take h)).mp hadj with hh | hh
      · exact hh
      · exact absurd (hh.1 ▸ hx) hb0nt
  · intro x hx y hy hadj
    rw [List.mem_append, List.mem_reverse] at hy
    rcases hy with h | h
    · obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hx
      obtain ⟨s, hs, rfl⟩ := mem_drop_iff_exists_getElem.mp h
      have hh := (path_adj_iff (hp 0).1 ht hs).mp hadj
      omega
    · rcases (hedge 0 2 (by decide) x (List.mem_of_mem_take hx) y h).mp hadj with hh | hh
      · exact hh
      · exact absurd (hh.1 ▸ hx) hb0nt
  · intro x hx y hy hadj
    rw [List.mem_append, List.mem_reverse] at hx hy
    rcases hx with h1 | h1
    · rcases hy with h | h
      · exact absurd hadj (hnoTail x h1 0 y (List.mem_of_mem_drop h) (by decide))
      · exact absurd hadj (hnoTail x h1 2 y h (by decide))
    · rcases hy with h | h
      · rcases (hedge 1 0 (by decide) x (List.mem_of_mem_take h1) y
          (List.mem_of_mem_drop h)).mp hadj with hh | hh
        · exact absurd (hh.2 ▸ h) ha0nd
        · exact absurd (hh.1 ▸ h1) hb1nt
      · rcases (hedge 1 2 (by decide) x (List.mem_of_mem_take h1) y h).mp hadj with hh | hh
        · exact hh
        · exact absurd (hh.1 ▸ h1) hb1nt

omit [DecidableEq V] [Fintype V] in
/-- If `f₁` has two nonadjacent neighbours on `R 0` and `fn` has a neighbour on `R 1` other than
`b 1`, then `f₁` links onto `a`, a contradiction. -/
private theorem link_nonadjacent_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn) (hn : 2 ≤ f.length)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hN1 : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj f₁ x → i = 0)
    (hNn : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj fn x → i = 1)
    (hNint : ∀ x ∈ f, x ≠ f₁ → x ≠ fn → ∀ (i : Fin 3) (y : V), y ∈ R i → ¬ G.Adj x y)
    {k0 k0' k1 : ℕ} (hk0 : k0 < (R 0).length) (hk0' : k0' < (R 0).length)
    (hk1 : k1 < (R 1).length)
    (hc1 : G.Adj f₁ ((R 0)[k0]'hk0)) (hd1 : G.Adj f₁ ((R 0)[k0']'hk0'))
    (hc2 : G.Adj fn ((R 1)[k1]'hk1))
    (hk1min : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj fn ((R 1)[t]'ht) → k1 ≤ t)
    (hgap : k0 + 1 < k0')
    (hb1 : (R 1)[k1]'hk1 ≠ b 1) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hAtri, -, -, hp, -⟩ := formPrism_family.mp hprism
  obtain ⟨⟨-, hnd0, -⟩, -, -⟩ := hp 0
  obtain ⟨⟨-, hnd1, -⟩, -, -⟩ := hp 1
  obtain ⟨-, hndf, -⟩ := hf.1
  have hflen : 0 < f.length := by omega
  have h1f : 1 < f.length := by omega
  have hf0 : f[0]'hflen = f₁ := getElem_zero_of_head? hf.2.1 hflen
  have htail : IsPathFrom G (f.drop 1) (f[1]'h1f) fn := isPathFrom_drop hf h1f
  have hmemtail : ∀ x ∈ f.drop 1, x ∈ f ∧ x ≠ f₁ := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_drop_iff_exists_getElem.mp hx
    refine ⟨List.getElem_mem _, fun hc => ?_⟩
    rw [← hf0] at hc
    have := hndf.getElem_inj_iff.mp hc
    omega
  have hnoTail : ∀ x ∈ f.drop 1, ∀ (i : Fin 3) (y : V), y ∈ R i → i ≠ 1 → ¬ G.Adj x y := by
    intro x hx i y hy hi hadj
    obtain ⟨hxf, hxne1⟩ := hmemtail x hx
    by_cases hxn : x = fn
    · exact hi (hNn i y hy (hxn ▸ hadj))
    · exact hNint x hxf hxne1 hxn i y hy hadj
  have hP2 : IsPathFrom G (f.drop 1 ++ ((R 1).take (k1 + 1)).reverse) (f[1]'h1f) (a 1) := by
    refine glue_path htail (isPathFrom_reverse (isPathFrom_take_succ (hp 1) hk1)) ?_ ?_
    · intro x hx hy
      rw [List.mem_reverse] at hy
      exact hfK x (hmemtail x hx).1 1 (List.mem_of_mem_take hy)
    · intro x hx y hy
      rw [List.mem_reverse] at hy
      obtain ⟨hxf, hxne1⟩ := hmemtail x hx
      refine ⟨fun hadj => ?_, by rintro ⟨rfl, rfl⟩; exact hc2⟩
      by_cases hxn : x = fn
      · subst hxn
        obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hy
        exact ⟨rfl, hnd1.getElem_inj_iff.mpr (by have := hk1min t ht hadj; omega)⟩
      · exact absurd hadj (hNint x hxf hxne1 hxn 1 y (List.mem_of_mem_take hy))
  have hmemP2 : ∀ x : V, x ∈ f.drop 1 ++ ((R 1).take (k1 + 1)).reverse ↔
      (x ∈ f.drop 1 ∨ x ∈ (R 1).take (k1 + 1)) := fun x => by rw [List.mem_append, List.mem_reverse]
  have hP3 := glue_drop_reverse_prism hprism hk0' (by omega)
  have hmemP3 : ∀ y : V, y ∈ (R 0).drop k0' ++ (R 2).reverse ↔
      (y ∈ (R 0).drop k0' ∨ y ∈ R 2) := fun y => by rw [List.mem_append, List.mem_reverse]
  have hadj01 : G.Adj f₁ (f[1]'h1f) := by
    have h := (path_adj_iff hf.1 hflen h1f).mpr (Or.inl rfl)
    rwa [hf0] at h
  obtain ⟨c12, c13, c23⟩ := link_nonadjacent_path_cross_edges hprism hnoTail hk0' hk1 hgap hb1
  have hdisjTD := disjoint_take_succ_drop hnd0 (by omega : k0 < k0')
  have hlink := vertexCanBeLinkedOntoTriangle_of_paths (v := f₁)
    (isPathFrom_take_succ (hp 0) hk0).1 hP2.1 hP3.1
    (fun x hx hx2 => ((hmemP2 x).mp hx2).elim
      (fun h => hfK x (hmemtail x h).1 0 (List.mem_of_mem_take hx))
      (fun h => FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 1)
        (List.mem_of_mem_take hx) (List.mem_of_mem_take h)))
    (fun x hx hx3 => ((hmemP3 x).mp hx3).elim (hdisjTD x hx)
      (FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 2) (List.mem_of_mem_take hx)))
    (fun x hx hx3 => ((hmemP2 x).mp hx).elim
      (fun h1 => ((hmemP3 x).mp hx3).elim
        (fun h => hfK x (hmemtail x h1).1 0 (List.mem_of_mem_drop h))
        (fun h => hfK x (hmemtail x h1).1 2 h))
      (fun h1 => ((hmemP3 x).mp hx3).elim
        (fun h => FormPrism.paths_disjoint hprism (by decide : (1 : Fin 3) ≠ 0)
          (List.mem_of_mem_take h1) (List.mem_of_mem_drop h))
        (FormPrism.paths_disjoint hprism (by decide : (1 : Fin 3) ≠ 2)
          (List.mem_of_mem_take h1))))
    (Or.inl (isPathFrom_take_succ (hp 0) hk0).2.1) (Or.inr hP2.2.2) (Or.inr hP3.2.2)
    (hAtri 0 1 (by decide)) (hAtri 0 2 (by decide)) (hAtri 1 2 (by decide))
    c12 c13 c23
    ⟨(R 0)[k0]'hk0, mem_of_getLast?_eq_some (isPathFrom_take_succ (hp 0) hk0).2.2, hc1⟩
    ⟨f[1]'h1f, (hmemP2 _).mpr (Or.inl (mem_of_head?_eq_some htail.2.1)), hadj01⟩
    ⟨(R 0)[k0']'hk0', (hmemP3 _).mpr
      (Or.inl (mem_of_head?_eq_some (isPathFrom_drop (hp 0) hk0').2.1)), hd1⟩
  have hnotA : ∀ i : Fin 3, i ≠ 0 → ¬ G.Adj f₁ (a i) := fun i hi hadj =>
    hi (hN1 i (a i) (mem_of_head?_eq_some (hp i).2.1) hadj)
  rcases adj_two_of_linked_onto_triangle G hG f₁ (a 0) (a 1) (a 2) hlink with h | h | h
  exacts [hnotA 1 (by decide) h.2, hnotA 2 (by decide) h.2, hnotA 1 (by decide) h.1]

omit [DecidableEq V] [Fintype V] in
/-- Cross-edge conditions for linking `(R 0)[j0 + 1]` onto `a` when `(R 0)[j0 + 1]` is the unique
neighbour of `f₁` on `R 0`. -/
private theorem link_equal_path_cross_edges {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hN1 : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj f₁ x → i = 0)
    (hNn : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj fn x → i = 1)
    (hNint : ∀ x ∈ f, x ≠ f₁ → x ≠ fn → ∀ (i : Fin 3) (y : V), y ∈ R i → ¬ G.Adj x y)
    {j0 k1 : ℕ} (hk0 : j0 + 1 < (R 0).length) (hk1 : k1 < (R 1).length)
    (honly0 : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj f₁ ((R 0)[t]'ht) → t = j0 + 1)
    (hb1 : (R 1)[k1]'hk1 ≠ b 1) :
    (∀ x ∈ (R 0).take (j0 + 1), ∀ y ∈ f ++ ((R 1).take (k1 + 1)).reverse,
      G.Adj x y → x = a 0 ∧ y = a 1) ∧
    (∀ x ∈ (R 0).take (j0 + 1), ∀ y ∈ (R 0).drop (j0 + 2) ++ (R 2).reverse,
      G.Adj x y → x = a 0 ∧ y = a 2) ∧
    (∀ x ∈ f ++ ((R 1).take (k1 + 1)).reverse, ∀ y ∈ (R 0).drop (j0 + 2) ++ (R 2).reverse,
      G.Adj x y → x = a 1 ∧ y = a 2) := by
  classical
  obtain ⟨-, -, -, hp, hedge⟩ := formPrism_family.mp hprism
  have hb0nt : b 0 ∉ (R 0).take (j0 + 1) := notMem_take_succ_last (hp 0) hk0
  have ha0nd : a 0 ∉ (R 0).drop (j0 + 2) := notMem_drop_head (hp 0) (by omega)
  have hb1nt : b 1 ∉ (R 1).take (k1 + 1) := notMem_take_succ_last_of_ne (hp 1) hk1 hb1
  have hfR0_ne : ∀ x ∈ f, ∀ (t : ℕ) (ht : t < (R 0).length), t ≠ j0 + 1 →
      ¬ G.Adj x ((R 0)[t]'ht) := by
    intro x hx t ht hne hadj
    by_cases hx1 : x = f₁
    · subst hx1; exact hne (honly0 t ht hadj)
    by_cases hxn : x = fn
    · subst hxn; exact absurd (hNn 0 _ (List.getElem_mem ht) hadj) (by decide)
    · exact hNint x hx hx1 hxn 0 _ (List.getElem_mem ht) hadj
  have hfR2 : ∀ x ∈ f, ∀ y ∈ R 2, ¬ G.Adj x y := by
    intro x hx y hy hadj
    by_cases hx1 : x = f₁
    · subst hx1; exact absurd (hN1 2 y hy hadj) (by decide)
    by_cases hxn : x = fn
    · subst hxn; exact absurd (hNn 2 y hy hadj) (by decide)
    · exact hNint x hx hx1 hxn 2 y hy hadj
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hadj
    rw [List.mem_append, List.mem_reverse] at hy
    rcases hy with h | h
    · obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hx
      exact absurd hadj.symm (hfR0_ne y h t ht (by omega))
    · rcases (hedge 0 1 (by decide) x (List.mem_of_mem_take hx) y
        (List.mem_of_mem_take h)).mp hadj with hh | hh
      · exact hh
      · exact absurd (hh.1 ▸ hx) hb0nt
  · intro x hx y hy hadj
    rw [List.mem_append, List.mem_reverse] at hy
    rcases hy with h | h
    · obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hx
      obtain ⟨s, hs, rfl⟩ := mem_drop_iff_exists_getElem.mp h
      have hh := (path_adj_iff (hp 0).1 ht hs).mp hadj
      omega
    · rcases (hedge 0 2 (by decide) x (List.mem_of_mem_take hx) y h).mp hadj with hh | hh
      · exact hh
      · exact absurd (hh.1 ▸ hx) hb0nt
  · intro x hx y hy hadj
    rw [List.mem_append, List.mem_reverse] at hx hy
    rcases hx with h1 | h1
    · rcases hy with h | h
      · obtain ⟨s, hs, rfl⟩ := mem_drop_iff_exists_getElem.mp h
        exact absurd hadj (hfR0_ne x h1 (j0 + 2 + s) hs (by omega))
      · exact absurd hadj (hfR2 x h1 y h)
    · rcases hy with h | h
      · rcases (hedge 1 0 (by decide) x (List.mem_of_mem_take h1) y
          (List.mem_of_mem_drop h)).mp hadj with hh | hh
        · exact absurd (hh.2 ▸ h) ha0nd
        · exact absurd (hh.1 ▸ h1) hb1nt
      · rcases (hedge 1 2 (by decide) x (List.mem_of_mem_take h1) y h).mp hadj with hh | hh
        · exact hh
        · exact absurd (hh.1 ▸ h1) hb1nt

omit [DecidableEq V] [Fintype V] in
/-- If `(R 0)[j0 + 1]` is the unique neighbour of `f₁` on `R 0` and the first neighbour of `fn` on
`R 1` is not `b 1`, then `(R 0)[j0 + 1]` links onto `a`, a contradiction. -/
private theorem link_equal_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hN1 : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj f₁ x → i = 0)
    (hNn : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj fn x → i = 1)
    (hNint : ∀ x ∈ f, x ≠ f₁ → x ≠ fn → ∀ (i : Fin 3) (y : V), y ∈ R i → ¬ G.Adj x y)
    {j0 k1 : ℕ} (hk0 : j0 + 1 < (R 0).length) (hk1 : k1 < (R 1).length)
    (hc1 : G.Adj f₁ ((R 0)[j0 + 1]'hk0)) (hc2 : G.Adj fn ((R 1)[k1]'hk1))
    (honly0 : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj f₁ ((R 0)[t]'ht) → t = j0 + 1)
    (hk1min : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj fn ((R 1)[t]'ht) → k1 ≤ t)
    (hb1 : (R 1)[k1]'hk1 ≠ b 1) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hAtri, -, hABne, hp, hedge⟩ := formPrism_family.mp hprism
  have hj0 : j0 < (R 0).length := by omega
  obtain ⟨⟨-, hnd0, -⟩, hhead0?, -⟩ := hp 0
  obtain ⟨⟨-, hnd1, -⟩, -, -⟩ := hp 1
  have hfirst0 : (R 0)[0]'(by omega) = a 0 := getElem_zero_of_head? hhead0? (by omega)
  have hP2 : IsPathFrom G (f ++ ((R 1).take (k1 + 1)).reverse) f₁ (a 1) := by
    refine glue_path hf (isPathFrom_reverse (isPathFrom_take_succ (hp 1) hk1)) ?_ ?_
    · intro x hx hy
      rw [List.mem_reverse] at hy
      exact hfK x hx 1 (List.mem_of_mem_take hy)
    · intro x hx y hy
      rw [List.mem_reverse] at hy
      refine ⟨fun hadj => ?_, by rintro ⟨rfl, rfl⟩; exact hc2⟩
      by_cases hxn : x = fn
      · subst hxn
        obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hy
        exact ⟨rfl, hnd1.getElem_inj_iff.mpr (by have := hk1min t ht hadj; omega)⟩
      by_cases hx1 : x = f₁
      · subst hx1
        exact absurd (hN1 1 y (List.mem_of_mem_take hy) hadj) (by decide)
      · exact absurd hadj (hNint x hx hx1 hxn 1 y (List.mem_of_mem_take hy))
  have hmemP2 : ∀ x : V, x ∈ f ++ ((R 1).take (k1 + 1)).reverse ↔
      (x ∈ f ∨ x ∈ (R 1).take (k1 + 1)) := fun x => by rw [List.mem_append, List.mem_reverse]
  have hmemP3 : ∀ y : V, y ∈ (R 0).drop (j0 + 2) ++ (R 2).reverse ↔
      (y ∈ (R 0).drop (j0 + 2) ∨ y ∈ R 2) := fun y => by rw [List.mem_append, List.mem_reverse]
  obtain ⟨hP3l, hP3e, hP3n⟩ := drop_append_reverse_path_and_nbr hprism hk0
  obtain ⟨c12, c13, c23⟩ :=
    link_equal_path_cross_edges hprism hN1 hNn hNint hk0 hk1 honly0 hb1
  have hdisjTD := disjoint_take_succ_drop hnd0 (by omega : j0 < j0 + 2)
  have hlink := vertexCanBeLinkedOntoTriangle_of_paths (v := (R 0)[j0 + 1]'hk0)
    (isPathFrom_take_succ (hp 0) hj0).1 hP2.1 hP3l
    (fun x hx hx2 => ((hmemP2 x).mp hx2).elim (fun h => hfK x h 0 (List.mem_of_mem_take hx))
      (fun h => FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 1)
        (List.mem_of_mem_take hx) (List.mem_of_mem_take h)))
    (fun x hx hx3 => ((hmemP3 x).mp hx3).elim (hdisjTD x hx)
      (FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 2) (List.mem_of_mem_take hx)))
    (fun x hx hx3 => ((hmemP2 x).mp hx).elim
      (fun h1 => ((hmemP3 x).mp hx3).elim
        (fun h => hfK x h1 0 (List.mem_of_mem_drop h)) (fun h => hfK x h1 2 h))
      (fun h1 => ((hmemP3 x).mp hx3).elim
        (fun h => FormPrism.paths_disjoint hprism (by decide : (1 : Fin 3) ≠ 0)
          (List.mem_of_mem_take h1) (List.mem_of_mem_drop h))
        (FormPrism.paths_disjoint hprism (by decide : (1 : Fin 3) ≠ 2)
          (List.mem_of_mem_take h1))))
    (Or.inl (isPathFrom_take_succ (hp 0) hj0).2.1) (Or.inr hP2.2.2) (Or.inr hP3e)
    (hAtri 0 1 (by decide)) (hAtri 0 2 (by decide)) (hAtri 1 2 (by decide))
    c12 c13 c23
    ⟨(R 0)[j0]'hj0, mem_of_getLast?_eq_some (isPathFrom_take_succ (hp 0) hj0).2.2,
      (path_adj_succ (hp 0).1 hk0).symm⟩
    ⟨f₁, (hmemP2 _).mpr (Or.inl (mem_of_head?_eq_some hf.2.1)), hc1.symm⟩
    hP3n
  have hnotA : ∀ i : Fin 3, i ≠ 0 → ¬ G.Adj ((R 0)[j0 + 1]'hk0) (a i) := by
    intro i hi hadj
    have hai : a i ∈ R i := mem_of_head?_eq_some (hp i).2.1
    rcases (hedge 0 i (Ne.symm hi) _ (List.getElem_mem hk0) (a i) hai).mp hadj with hh | hh
    · have h0 : (R 0)[j0 + 1]'hk0 = (R 0)[0]'(by omega) := by rw [hh.1, hfirst0]
      have := hnd0.getElem_inj_iff.mp h0
      omega
    · exact hABne i i hh.2
  rcases adj_two_of_linked_onto_triangle G hG ((R 0)[j0 + 1]'hk0) (a 0) (a 1) (a 2) hlink with
    h | h | h
  exacts [hnotA 1 (by decide) h.2, hnotA 2 (by decide) h.2, hnotA 1 (by decide) h.1]

omit [DecidableEq V] [Fintype V] in
/-- Symmetric version of `link_equal_path` obtained by exchanging the two triangles `a` and `b`. -/
private theorem link_equal_path_mirror [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hN1 : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj f₁ x → i = 0)
    (hNn : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj fn x → i = 1)
    (hNint : ∀ x ∈ f, x ≠ f₁ → x ≠ fn → ∀ (i : Fin 3) (y : V), y ∈ R i → ¬ G.Adj x y)
    {m0 k1' : ℕ} (hm0lt : m0 < (R 0).length) (hm0 : m0 + 1 < (R 0).length)
    (hk1' : k1' < (R 1).length)
    (hc1 : G.Adj f₁ ((R 0)[m0]'hm0lt)) (hd2 : G.Adj fn ((R 1)[k1']'hk1'))
    (honly0 : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj f₁ ((R 0)[t]'ht) → t = m0)
    (hk1max : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj fn ((R 1)[t]'ht) → t ≤ k1')
    (ha1 : (R 1)[k1']'hk1' ≠ a 1) : False := by
  have hrev : FormPrism G b a (R 0).reverse (R 1).reverse (R 2).reverse := formPrism_swap hprism
  let j0 := (R 0).length - 2 - m0
  let r1 := (R 1).length - 1 - k1'
  have hj01 : j0 + 1 < (R 0).reverse.length := by rw [List.length_reverse]; omega
  have hr1 : r1 < (R 1).reverse.length := by rw [List.length_reverse]; omega
  have heq0 : (R 0).reverse[j0 + 1]'hj01 = (R 0)[m0]'hm0lt := by
    rw [List.getElem_reverse]; congr 1; omega
  have heq1 : (R 1).reverse[r1]'hr1 = (R 1)[k1']'hk1' := by
    rw [List.getElem_reverse]; congr 1; omega
  refine link_equal_path (R := fun i => (R i).reverse) hG hrev hf
    (fun x hx i h => hfK x hx i (List.mem_reverse.mp h))
    (fun i x hx => hN1 i x (List.mem_reverse.mp hx))
    (fun i x hx => hNn i x (List.mem_reverse.mp hx))
    (fun x hx hx1 hxn i y hy => hNint x hx hx1 hxn i y (List.mem_reverse.mp hy))
    hj01 hr1 (heq0 ▸ hc1) (heq1 ▸ hd2) ?_ ?_ (heq1 ▸ ha1)
  · intro t ht hadj
    rw [List.getElem_reverse] at hadj
    have hlen : t < (R 0).length := by rw [List.length_reverse] at ht; exact ht
    have hidx := honly0 ((R 0).length - 1 - t) (by omega) hadj
    omega
  · intro t ht hadj
    rw [List.getElem_reverse] at hadj
    have hlen : t < (R 1).length := by rw [List.length_reverse] at ht; exact ht
    have hidx := hk1max ((R 1).length - 1 - t) (by omega) hadj
    omega

omit [DecidableEq V] [Fintype V] in
/-- If `f₁` has attachments only on `R 0` and `fn` only on `R 1`, and the combined attachments do
not lie in `a` or in `b`, then `f₁` has two distinct neighbours on `R 0`. -/
private theorem two_attachments_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hN1 : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj f₁ x → i = 0)
    (hNn : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj fn x → i = 1)
    (hNint : ∀ x ∈ f, x ≠ f₁ → x ≠ fn → ∀ (i : Fin 3) (y : V), y ∈ R i → ¬ G.Adj x y)
    (hnotA : ¬ ∀ x : V, ((x ∈ R 0 ∧ G.Adj f₁ x) ∨ (x ∈ R 1 ∧ G.Adj fn x)) →
      (x = a 0 ∨ x = a 1 ∨ x = a 2))
    (hnotB : ¬ ∀ x : V, ((x ∈ R 0 ∧ G.Adj f₁ x) ∨ (x ∈ R 1 ∧ G.Adj fn x)) →
      (x = b 0 ∨ x = b 1 ∨ x = b 2))
    (hmeet0 : ∃ x ∈ R 0, G.Adj f₁ x) (hmeet1 : ∃ x ∈ R 1, G.Adj fn x) :
    ∃ x ∈ R 0, ∃ y ∈ R 0, x ≠ y ∧ G.Adj f₁ x ∧ G.Adj f₁ y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  have hlen2 := FormPrism.two_le_length hprism
  obtain ⟨⟨-, hnd0, -⟩, hhead0?, hlast0?⟩ := hp 0
  obtain ⟨⟨-, hnd1, -⟩, hhead1?, hlast1?⟩ := hp 1
  have hfirst0 : (R 0)[0]'(by have := hlen2 0; omega) = a 0 :=
    getElem_zero_of_head? hhead0? (by have := hlen2 0; omega)
  have hlast0 : (R 0)[(R 0).length - 1]'(by have := hlen2 0; omega) = b 0 :=
    getElem_last_of_getLast? hlast0? (by have := hlen2 0; omega)
  have hfirst1 : (R 1)[0]'(by have := hlen2 1; omega) = a 1 :=
    getElem_zero_of_head? hhead1? (by have := hlen2 1; omega)
  have hlast1 : (R 1)[(R 1).length - 1]'(by have := hlen2 1; omega) = b 1 :=
    getElem_last_of_getLast? hlast1? (by have := hlen2 1; omega)
  obtain ⟨k0, hk0, -, hc1, -, -, -, hk0min⟩ := exists_first_attachment (hp 0) hmeet0
  obtain ⟨k0', hk0', -, hd1, -, -, -, hk0max⟩ := exists_last_attachment (hp 0) hmeet0
  obtain ⟨k1, hk1, -, hc2, -, -, -, hk1min⟩ := exists_first_attachment (hp 1) hmeet1
  obtain ⟨k1', hk1', -, hd2, -, -, -, hk1max⟩ := exists_last_attachment (hp 1) hmeet1
  have hk1le : k1 ≤ k1' := hk1min k1' hk1' hd2
  rcases Nat.lt_or_ge k0 k0' with hlt | hge
  · exact ⟨(R 0)[k0]'hk0, List.getElem_mem _, (R 0)[k0']'hk0', List.getElem_mem _,
      fun hc => absurd (hnd0.getElem_inj_iff.mp hc) (by omega), hc1, hd1⟩
  exfalso
  have honly0 : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj f₁ ((R 0)[t]'ht) → t = k0 := by
    intro t ht hadj
    have h1 := hk0min t ht hadj
    have h2 := hk0max t ht hadj
    omega
  by_cases hbr1 : 1 ≤ k0 ∧ (R 1)[k1]'hk1 ≠ b 1
  · obtain ⟨j0, hj0⟩ : ∃ j0, k0 = j0 + 1 := ⟨k0 - 1, by omega⟩
    subst hj0
    exact link_equal_path hG hprism hf hfK hN1 hNn hNint hk0 hk1 hc1 hc2 honly0 hk1min hbr1.2
  by_cases hbr2 : k0 + 1 < (R 0).length ∧ (R 1)[k1']'hk1' ≠ a 1
  · exact link_equal_path_mirror hG hprism hf hfK hN1 hNn hNint hk0 hbr2.1 hk1' hc1 hd2
      honly0 hk1max hbr2.2
  rcases Nat.eq_zero_or_pos k0 with hk00 | hk0pos
  · apply hnotA
    have hd1a : (R 1)[k1']'hk1' = a 1 := by
      by_contra hcon
      exact hbr2 ⟨by have := hlen2 0; omega, hcon⟩
    have hk1'0 : k1' = 0 := hnd1.getElem_inj_iff.mp (by rw [hd1a, hfirst1])
    rintro x (⟨hx0, hadj⟩ | ⟨hx1, hadj⟩)
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx0
      have h0 : (R 0)[t]'ht = (R 0)[0]'(by have := hlen2 0; omega) :=
        hnd0.getElem_inj_iff.mpr (by have := honly0 t ht hadj; omega)
      rw [h0, hfirst0]
      exact Or.inl rfl
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx1
      have h0 : (R 1)[t]'ht = (R 1)[0]'(by have := hlen2 1; omega) :=
        hnd1.getElem_inj_iff.mpr (by have := hk1max t ht hadj; omega)
      rw [h0, hfirst1]
      exact Or.inr (Or.inl rfl)
  · apply hnotB
    have hc1b : (R 1)[k1]'hk1 = b 1 := by
      by_contra hcon
      exact hbr1 ⟨hk0pos, hcon⟩
    have hk1eq : k1 = (R 1).length - 1 := hnd1.getElem_inj_iff.mp (by rw [hc1b, hlast1])
    have hk0end : k0 + 1 = (R 0).length := by
      by_contra hcon
      refine hbr2 ⟨by omega, ?_⟩
      intro hd1a
      have hk1'0 : k1' = 0 := hnd1.getElem_inj_iff.mp (by rw [hd1a, hfirst1])
      have := hlen2 1
      omega
    rintro x (⟨hx0, hadj⟩ | ⟨hx1, hadj⟩)
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx0
      have h0 : (R 0)[t]'ht = (R 0)[(R 0).length - 1]'(by have := hlen2 0; omega) :=
        hnd0.getElem_inj_iff.mpr (by have := honly0 t ht hadj; omega)
      rw [h0, hlast0]
      exact Or.inl rfl
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx1
      have h0 : (R 1)[t]'ht = (R 1)[(R 1).length - 1]'(by have := hlen2 1; omega) :=
        hnd1.getElem_inj_iff.mpr (by have := hk1min t ht hadj; omega)
      rw [h0, hlast1]
      exact Or.inr (Or.inl rfl)

omit [DecidableEq V] [Fintype V] in
/-- If `fn` has two distinct neighbours on `R 1`, then the first and last neighbours of `f₁` on
`R 0` are consecutive or equal. -/
private theorem ends_adjacent_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hf : IsPathFrom G f f₁ fn) (hn : 2 ≤ f.length)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hN1 : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj f₁ x → i = 0)
    (hNn : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj fn x → i = 1)
    (hNint : ∀ x ∈ f, x ≠ f₁ → x ≠ fn → ∀ (i : Fin 3) (y : V), y ∈ R i → ¬ G.Adj x y)
    {k0 k0' k1 k1' : ℕ} (hk0 : k0 < (R 0).length) (hk0' : k0' < (R 0).length)
    (hk1 : k1 < (R 1).length) (hk1' : k1' < (R 1).length)
    (hc1 : G.Adj f₁ ((R 0)[k0]'hk0)) (hd1 : G.Adj f₁ ((R 0)[k0']'hk0'))
    (hc2 : G.Adj fn ((R 1)[k1]'hk1))
    (hk1min : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj fn ((R 1)[t]'ht) → k1 ≤ t)
    (hk1lt : k1 < k1') : k0' ≤ k0 + 1 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  have hlen2 := FormPrism.two_le_length hprism
  obtain ⟨⟨-, hnd1, -⟩, -, hlast1?⟩ := hp 1
  have hlast1 : (R 1)[(R 1).length - 1]'(by have := hlen2 1; omega) = b 1 :=
    getElem_last_of_getLast? hlast1? (by have := hlen2 1; omega)
  by_contra hcon
  have hb1 : (R 1)[k1]'hk1 ≠ b 1 := by
    intro h
    have := hnd1.getElem_inj_iff.mp (h.trans hlast1.symm)
    omega
  exact link_nonadjacent_path hG hprism hf hn hfK hN1 hNn hNint hk0 hk0' hk1 hc1 hd1 hc2
    hk1min (by omega) hb1

/-! ### Main theorem for attachments on two paths -/

omit [Fintype V] [DecidableEq V] in
/-- If a vertex has two distinct neighbours on a duplicate-free list, its first attachment index is
strictly smaller than its last attachment index. -/
private theorem first_lt_last_of_two_nbrs {G : SimpleGraph V} {p : List V} {v : V}
    (hnd : p.Nodup) {k k' : ℕ}
    (hkmin : ∀ (t : ℕ) (ht : t < p.length), G.Adj v (p[t]'ht) → k ≤ t)
    (hkmax : ∀ (t : ℕ) (ht : t < p.length), G.Adj v (p[t]'ht) → t ≤ k')
    (htwo : ∃ x ∈ p, ∃ y ∈ p, x ≠ y ∧ G.Adj v x ∧ G.Adj v y) : k < k' := by
  obtain ⟨x, hx, y, hy, hxy, hax, hay⟩ := htwo
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
  have h1 := hkmin s hs hax
  have h2 := hkmax s hs hax
  have h3 := hkmin t ht hay
  have h4 := hkmax t ht hay
  rcases Nat.lt_or_ge k k' with h | h
  · exact h
  · exact absurd (hnd.getElem_inj_iff.mpr (by omega : s = t)) hxy

omit [DecidableEq V] [Fintype V] in
/-- When `f₁` attaches to a consecutive pair on `R 0`, `fn` attaches to a consecutive pair on
`R 1`, and interior vertices of `f` have no neighbours in `K`, the first outcome holds. -/
private theorem prismPathOutcome_of_end_pairs [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {K : Set V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hf : IsPathFrom G f f₁ fn)
    (hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i)
    (hN1 : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj f₁ x → i = 0)
    (hNn : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj fn x → i = 1)
    (hNint : ∀ x ∈ f, x ≠ f₁ → x ≠ fn → ∀ (i : Fin 3) (y : V), y ∈ R i → ¬ G.Adj x y)
    {k0 k1 : ℕ} (hk0 : k0 < (R 0).length) (hk0' : k0 + 1 < (R 0).length)
    (hk1 : k1 < (R 1).length) (hk1' : k1 + 1 < (R 1).length)
    (hc1 : G.Adj f₁ ((R 0)[k0]'hk0)) (hd1 : G.Adj f₁ ((R 0)[k0 + 1]'hk0'))
    (hc2 : G.Adj fn ((R 1)[k1]'hk1)) (hd2 : G.Adj fn ((R 1)[k1 + 1]'hk1'))
    (hk0min : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj f₁ ((R 0)[t]'ht) → k0 ≤ t)
    (hk0max : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj f₁ ((R 0)[t]'ht) → t ≤ k0 + 1)
    (hk1min : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj fn ((R 1)[t]'ht) → k1 ≤ t)
    (hk1max : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj fn ((R 1)[t]'ht) → t ≤ k1 + 1) :
    PrismPathOutcome G a b R K f f₁ fn := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  obtain ⟨⟨-, hnd0, -⟩, -, -⟩ := hp 0
  obtain ⟨⟨-, hnd1, -⟩, -, -⟩ := hp 1
  have hKR : ∀ x : V, x ∈ K → ∃ i : Fin 3, x ∈ R i := by
    intro x hx
    rw [hK] at hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hno : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = (R 0)[k0]'hk0 ∨ k = (R 0)[k0 + 1]'hk0')) ∨
      (x = fn ∧ (k = (R 1)[k1]'hk1 ∨ k = (R 1)[k1 + 1]'hk1')) := by
    intro x hx kk hkkK hadj
    obtain ⟨i, hki⟩ := hKR kk hkkK
    by_cases hx1 : x = f₁
    · subst hx1
      have hi : i = 0 := hN1 i kk hki hadj
      subst hi
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hki
      have h1 := hk0min t ht hadj
      have h2 := hk0max t ht hadj
      rcases (by omega : t = k0 ∨ t = k0 + 1) with h | h
      · exact Or.inl ⟨rfl, Or.inl (hnd0.getElem_inj_iff.mpr h)⟩
      · exact Or.inl ⟨rfl, Or.inr (hnd0.getElem_inj_iff.mpr h)⟩
    by_cases hxn : x = fn
    · subst hxn
      have hi : i = 1 := hNn i kk hki hadj
      subst hi
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hki
      have h1 := hk1min t ht hadj
      have h2 := hk1max t ht hadj
      rcases (by omega : t = k1 ∨ t = k1 + 1) with h | h
      · exact Or.inr ⟨rfl, Or.inl (hnd1.getElem_inj_iff.mpr h)⟩
      · exact Or.inr ⟨rfl, Or.inr (hnd1.getElem_inj_iff.mpr h)⟩
    · exact absurd hadj (hNint x hx hx1 hxn i kk hki)
  refine ⟨a, b, R, Equiv.refl (Fin 3), rfl, Or.inl ⟨rfl, rfl⟩,
    Or.inl ⟨(R 0)[k0]'hk0, (R 0)[k0 + 1]'hk0', List.getElem_mem _, List.getElem_mem _,
      path_adj_succ (hp 0).1 hk0', hc1, hd1,
      (R 1)[k1]'hk1, (R 1)[k1 + 1]'hk1', List.getElem_mem _, List.getElem_mem _,
      path_adj_succ (hp 1).1 hk1', hc2, hd2, hno, ?_⟩⟩
  exact appears_k4_of_prism_path G hG a b R K
    f f₁ fn ((R 0)[k0]'hk0) ((R 0)[k0 + 1]'hk0') ((R 1)[k1]'hk1) ((R 1)[k1 + 1]'hk1')
    hprism hK hf (fun x hx hc => by obtain ⟨i, hi⟩ := hKR x hc; exact hfK x hx i hi)
    (List.getElem_mem _) (List.getElem_mem _) (path_adj_succ (hp 0).1 hk0') hc1 hd1
    (List.getElem_mem _) (List.getElem_mem _) (path_adj_succ (hp 1).1 hk1') hc2 hd2 hno

omit [DecidableEq V] [Fintype V] in
/-- Extracts endpoint-only attachment constraints and non-locality witnesses when `F \ {f₁}`
attaches only to `R 1` and `F \ {fn}` attaches only to `R 0`. -/
private theorem two_paths_attachment_data [Finite V] {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} {K F : Set V} {f : List V} {f₁ fn : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f}) (hn : 2 ≤ f.length)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hX1 : attachments G (F \ {f₁}) K ⊆ {v : V | v ∈ R 1})
    (hX2 : attachments G (F \ {fn}) K ⊆ {v : V | v ∈ R 0}) :
    (∀ x ∈ f, ∀ i : Fin 3, x ∉ R i) ∧
    (∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj f₁ x → i = 0) ∧
    (∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj fn x → i = 1) ∧
    (∀ x ∈ f, x ≠ f₁ → x ≠ fn → ∀ (i : Fin 3) (y : V), y ∈ R i → ¬ G.Adj x y) ∧
    (¬ ∀ x : V, ((x ∈ R 0 ∧ G.Adj f₁ x) ∨ (x ∈ R 1 ∧ G.Adj fn x)) →
      (x = a 0 ∨ x = a 1 ∨ x = a 2)) ∧
    (¬ ∀ x : V, ((x ∈ R 0 ∧ G.Adj f₁ x) ∨ (x ∈ R 1 ∧ G.Adj fn x)) →
      (x = b 0 ∨ x = b 1 ∨ x = b 2)) ∧
    (∃ x ∈ R 0, G.Adj f₁ x) ∧ (∃ x ∈ R 1, G.Adj fn x) := by
  classical
  have hf₁ne : f₁ ≠ fn := isPathFrom_ends_ne hf (by unfold pathLength; omega)
  have hf₁F : f₁ ∈ F := by rw [hfF]; exact mem_of_head?_eq_some hf.2.1
  have hfnF : fn ∈ F := by rw [hfF]; exact mem_of_getLast?_eq_some hf.2.2
  have hRK : ∀ i : Fin 3, ∀ x : V, x ∈ R i → x ∈ K := by
    intro i x hx
    rw [hK]
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases fin_three_cases i with rfl | rfl | rfl
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr hx]
  have hKR : ∀ x : V, x ∈ K → ∃ i : Fin 3, x ∈ R i := by
    intro x hx
    rw [hK] at hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hfK : ∀ x ∈ f, ∀ i : Fin 3, x ∉ R i := fun x hx i hxi =>
    (hFK (by rw [hfF]; exact hx)) (hRK i x hxi)
  have hN1 : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj f₁ x → i = 0 := by
    intro i x hxi hadj
    have h0 : x ∈ R 0 :=
      hX2 ⟨hRK i x hxi, f₁, ⟨hf₁F, Set.notMem_singleton_iff.mpr hf₁ne⟩, hadj.symm⟩
    by_contra hne
    exact FormPrism.paths_disjoint hprism (fun hc => hne hc.symm) h0 hxi
  have hNn : ∀ (i : Fin 3) (x : V), x ∈ R i → G.Adj fn x → i = 1 := by
    intro i x hxi hadj
    have h1 : x ∈ R 1 :=
      hX1 ⟨hRK i x hxi, fn, ⟨hfnF, Set.notMem_singleton_iff.mpr hf₁ne.symm⟩, hadj.symm⟩
    by_contra hne
    exact FormPrism.paths_disjoint hprism (fun hc => hne hc.symm) h1 hxi
  have hNint : ∀ x ∈ f, x ≠ f₁ → x ≠ fn → ∀ (i : Fin 3) (y : V), y ∈ R i → ¬ G.Adj x y := by
    intro x hx hx1 hxn i y hyi hadj
    have hxF : x ∈ F := by rw [hfF]; exact hx
    have h1 : y ∈ R 1 :=
      hX1 ⟨hRK i y hyi, x, ⟨hxF, Set.notMem_singleton_iff.mpr hx1⟩, hadj.symm⟩
    have h0 : y ∈ R 0 :=
      hX2 ⟨hRK i y hyi, x, ⟨hxF, Set.notMem_singleton_iff.mpr hxn⟩, hadj.symm⟩
    exact FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 1) h0 h1
  have hXsub : ∀ x : V, x ∈ attachments G F K →
      ((x ∈ R 0 ∧ G.Adj f₁ x) ∨ (x ∈ R 1 ∧ G.Adj fn x)) := by
    rintro x ⟨hxK, w, hwF, hadj⟩
    have hwf : w ∈ f := by rw [hfF] at hwF; exact hwF
    obtain ⟨i, hxi⟩ := hKR x hxK
    by_cases hw1 : w = f₁
    · subst hw1
      have hi : i = 0 := hN1 i x hxi hadj.symm
      subst hi; exact Or.inl ⟨hxi, hadj.symm⟩
    by_cases hwn : w = fn
    · subst hwn
      have hi : i = 1 := hNn i x hxi hadj.symm
      subst hi; exact Or.inr ⟨hxi, hadj.symm⟩
    · exact absurd hadj.symm (hNint w hwf hw1 hwn i x hxi)
  refine ⟨hfK, hN1, hNn, hNint, ?_, ?_, ?_, ?_⟩
  · intro hall
    refine hFloc (Or.inr (Or.inr (Or.inr (Or.inl fun x hx => ?_))))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hall x (hXsub x hx)
  · intro hall
    refine hFloc (Or.inr (Or.inr (Or.inr (Or.inr fun x hx => ?_))))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hall x (hXsub x hx)
  · by_contra hcon
    refine hFloc (Or.inr (Or.inl fun x hx => ?_))
    rcases hXsub x hx with ⟨h0, hadj⟩ | ⟨h1, -⟩
    · exact absurd ⟨x, h0, hadj⟩ hcon
    · exact h1
  · by_contra hcon
    refine hFloc (Or.inl fun x hx => ?_)
    rcases hXsub x hx with ⟨h0, -⟩ | ⟨h1, hadj⟩
    · exact h0
    · exact absurd ⟨x, h1, hadj⟩ hcon

omit [DecidableEq V] [Fintype V] in
/-- If the attachments of `F \ {f₁}` lie on the second path of the prism and those of `F \ {fn}` lie
on the first path, then the outcome holds for `f`. -/
theorem prismPathOutcome_of_two_paths [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (a b : Fin
    3 → V)
    (R : Fin 3 → List V)
    (K F : Set V) (f : List V) (f₁ fn : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ)
    (hf : IsPathFrom G f f₁ fn) (hfF : F = {x : V | x ∈ f}) (hn : 2 ≤ f.length)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hX1 : attachments G (F \ {f₁}) K ⊆ {v : V | v ∈ R 1})
    (hX2 : attachments G (F \ {fn}) K ⊆ {v : V | v ∈ R 0}) :
    PrismPathOutcome G a b R K f f₁ fn := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  obtain ⟨⟨-, hnd0, -⟩, -, -⟩ := hp 0
  obtain ⟨⟨-, hnd1, -⟩, -, -⟩ := hp 1
  obtain ⟨hfK, hN1, hNn, hNint, hnotA, hnotB, hmeet0, hmeet1⟩ :=
    two_paths_attachment_data hprism hK hFK hf hfF hn hFloc hX1 hX2
  -- Mirrored labelling: swap path indices `0` and `1` and traverse `f` backwards.
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hs0 : τ 0 = 1 := by decide
  have hs1 : τ 1 = 0 := by decide
  have hs2 : τ 2 = 2 := by decide
  have hprism' := formPrism_perm hprism τ
  have hfr : IsPathFrom G f.reverse fn f₁ := isPathFrom_reverse hf
  have hnr : 2 ≤ f.reverse.length := by rwa [List.length_reverse]
  have hfKr : ∀ x ∈ f.reverse, ∀ i : Fin 3, x ∉ R (τ i) :=
    fun x hx i => hfK x (List.mem_reverse.mp hx) _
  have hN1r : ∀ (i : Fin 3) (x : V), x ∈ R (τ i) → G.Adj fn x → i = 0 :=
    fun _ x hxi hadj => τ.injective ((hNn _ x hxi hadj).trans hs0.symm)
  have hNnr : ∀ (i : Fin 3) (x : V), x ∈ R (τ i) → G.Adj f₁ x → i = 1 :=
    fun _ x hxi hadj => τ.injective ((hN1 _ x hxi hadj).trans hs1.symm)
  have hNintr : ∀ x ∈ f.reverse, x ≠ fn → x ≠ f₁ → ∀ (i : Fin 3) (y : V),
      y ∈ R (τ i) → ¬ G.Adj x y :=
    fun x hx h1 h2 _ y hy => hNint x (List.mem_reverse.mp hx) h2 h1 _ y hy
  have hnotA' : ¬ ∀ x : V, ((x ∈ R (τ 0) ∧ G.Adj fn x) ∨ (x ∈ R (τ 1) ∧ G.Adj f₁ x)) →
      (x = a (τ 0) ∨ x = a (τ 1) ∨ x = a (τ 2)) := by
    rw [hs0, hs1, hs2]
    intro hall
    exact hnotA fun x hx => by have h := hall x hx.symm; tauto
  have hnotB' : ¬ ∀ x : V, ((x ∈ R (τ 0) ∧ G.Adj fn x) ∨ (x ∈ R (τ 1) ∧ G.Adj f₁ x)) →
      (x = b (τ 0) ∨ x = b (τ 1) ∨ x = b (τ 2)) := by
    rw [hs0, hs1, hs2]
    intro hall
    exact hnotB fun x hx => by have h := hall x hx.symm; tauto
  obtain ⟨k0, hk0, -, hc1, -, -, -, hk0min⟩ := exists_first_attachment (hp 0) hmeet0
  obtain ⟨k0', hk0', -, hd1, -, -, -, hk0max⟩ := exists_last_attachment (hp 0) hmeet0
  obtain ⟨k1, hk1, -, hc2, -, -, -, hk1min⟩ := exists_first_attachment (hp 1) hmeet1
  obtain ⟨k1', hk1', -, hd2, -, -, -, hk1max⟩ := exists_last_attachment (hp 1) hmeet1
  have hk0lt : k0 < k0' := first_lt_last_of_two_nbrs hnd0 hk0min hk0max
    (two_attachments_path hG hprism hf hfK hN1 hNn hNint hnotA hnotB hmeet0 hmeet1)
  have hk1lt : k1 < k1' := first_lt_last_of_two_nbrs hnd1 hk1min hk1max (by
    have htwo := two_attachments_path (R := fun i => R (τ i))
      hG hprism' hfr hfKr hN1r hNnr hNintr hnotA' hnotB'
      (by simp only [hs0]; exact hmeet1) (by simp only [hs1]; exact hmeet0)
    rwa [hs0] at htwo)
  have hk0succ : k0' = k0 + 1 := by
    have h := ends_adjacent_path hG hprism hf hn hfK hN1 hNn hNint hk0 hk0' hk1 hk1'
      hc1 hd1 hc2 hk1min hk1lt
    omega
  have hk1succ : k1' = k1 + 1 := by
    have h := ends_adjacent_path (R := fun i => R (τ i))
      hG hprism' hfr hnr hfKr hN1r hNnr hNintr hk1 hk1' hk0 hk0' hc2 hd2 hc1 hk0min hk0lt
    omega
  subst hk0succ
  subst hk1succ
  exact prismPathOutcome_of_end_pairs hG hprism hK hf hfK hN1 hNn hNint hk0 hk0' hk1 hk1'
    hc1 hd1 hc2 hd2 hk0min hk0max hk1min hk1max

end PaperLib.PerfectGraph
