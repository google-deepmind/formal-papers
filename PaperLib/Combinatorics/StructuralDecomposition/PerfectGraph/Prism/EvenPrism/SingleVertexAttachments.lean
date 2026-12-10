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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.PrismTriangleLink
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Attachments of a single vertex to a prism

For a vertex `v` with neighbours on a path of a prism, this file finds the neighbours closest to
each end and the subpaths they cut off. Using the triangle linking lemma several times, it shows how
`v` can attach. It also collects facts about prisms and about list prefixes and suffixes.

## Main results

* `exists_first_attachment`: the neighbour of `v` closest to the first end
* `vertexCanBeLinkedOntoTriangle_of_paths`: three paths give a link onto a triangle
* `prismPathOutcome_of_neighbours_on_all_paths`: the outcome when `v` sees all three paths
* `exists_two_neighbours_on_first_path`: `v` has two neighbours on a path it sees
* `attachment_indices_consecutive`: the two outer neighbours on the first path are consecutive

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

/-! ### Prism path properties -/

omit [Fintype V] [DecidableEq V] in
/-- If `a k` lies on the path `R i` of a prism, then `k = i`. -/
theorem FormPrism.index_eq_of_a_mem {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) (i k : Fin 3) (hk : a k ∈ R i) : k = i := by
  obtain ⟨hA, hB, hAB, hp, hedge⟩ := formPrism_family.mp h
  have hthird : ∀ i k : Fin 3, i ≠ k → ∃ m : Fin 3, m ≠ i ∧ m ≠ k := by decide
  by_contra hne
  obtain ⟨m, hmi, hmk⟩ := hthird i k (fun hc => hne hc.symm)
  have hmemA : ∀ j : Fin 3, a j ∈ R j := fun j => mem_of_head?_eq_some (hp j).2.1
  have h1 := (hedge i m (Ne.symm hmi) (a k) hk (a m) (hmemA m)).mp (hA k m (Ne.symm hmk))
  rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
  · have h2 := hA k i hne
    rw [h1] at h2
    exact G.irrefl h2
  · exact hAB k i h1

omit [Fintype V] [DecidableEq V] in
/-- If `b k` lies on the path `R i` of a prism, then `k = i`. -/
theorem FormPrism.index_eq_of_b_mem {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) (i k : Fin 3) (hk : b k ∈ R i) : k = i := by
  obtain ⟨hA, hB, hAB, hp, hedge⟩ := formPrism_family.mp h
  have hthird : ∀ i k : Fin 3, i ≠ k → ∃ m : Fin 3, m ≠ i ∧ m ≠ k := by decide
  by_contra hne
  obtain ⟨m, hmi, hmk⟩ := hthird i k (fun hc => hne hc.symm)
  have hmemB : ∀ j : Fin 3, b j ∈ R j := fun j => mem_of_getLast?_eq_some (hp j).2.2
  have h1 := (hedge i m (Ne.symm hmi) (b k) hk (b m) (hmemB m)).mp (hB k m (Ne.symm hmk))
  rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hAB i k h1.symm
  · have h2 := hB k i hne
    rw [h1] at h2
    exact G.irrefl h2

omit [Fintype V] [DecidableEq V] in
/-- Each path of a prism has at least two vertices. -/
theorem FormPrism.two_le_length {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) (k : Fin 3) : 2 ≤ (R k).length := by
  obtain ⟨hA, hB, hAB, hp, hedge⟩ := formPrism_family.mp h
  by_contra hcon
  have h1 : (R k) ≠ [] := (hp k).1.1
  have h2 : 0 < (R k).length := List.length_pos_of_ne_nil h1
  have h3 : (R k).length = 1 := by omega
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h3
  have e1 : (R k).head? = some (a k) := (hp k).2.1
  have e2 : (R k).getLast? = some (b k) := (hp k).2.2
  rw [hc] at e1 e2
  simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at e1 e2
  exact hAB k k (e1.symm.trans e2)

omit [DecidableEq V] [Fintype V] in
/-- The three paths of a prism are pairwise vertex-disjoint. -/
theorem FormPrism.paths_disjoint [Finite V] {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 →
    List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) {x : V}
    (hxi : x ∈ R i) (hxj : x ∈ R j) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hA, hB, hAB, hp, hedge⟩ := formPrism_family.mp h
  obtain ⟨z, hzj, hxz⟩ : ∃ z : V, z ∈ R j ∧ G.Adj x z := by
    obtain ⟨t, ht, hxt⟩ := List.getElem_of_mem hxj
    have hL := FormPrism.two_le_length h j
    by_cases hc : t + 1 < (R j).length
    · refine ⟨(R j)[t + 1], List.getElem_mem _, ?_⟩
      have hh := (path_adj_iff (hp j).1 ht hc).mpr (Or.inl rfl)
      rw [hxt] at hh
      exact hh
    · have ht1 : 1 ≤ t := by omega
      have hlt : t - 1 < (R j).length := by omega
      refine ⟨(R j)[t - 1], List.getElem_mem _, ?_⟩
      have hh := (path_adj_iff (hp j).1 ht hlt).mpr (Or.inr (by omega))
      rw [hxt] at hh
      exact hh
  rcases (hedge i j hij x hxi z hzj).mp hxz with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hij (FormPrism.index_eq_of_a_mem h j i (h1 ▸ hxj))
  · exact hij (FormPrism.index_eq_of_b_mem h j i (h1 ▸ hxj))

/-! ### Linking a vertex onto a triangle via prism subpaths -/

omit [DecidableEq V] [Fintype V] in
/-- Three subpaths of the three prism paths, each starting or ending at `a i`, with at most one
containing its `b`-end and each containing a neighbour of `v`, link `v` onto the triangle `a`. -/
private theorem link_onto_A [Finite V] {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2)) (v : V) (p : Fin 3 → List V)
    (hpath : ∀ i : Fin 3, IsPathList G (p i))
    (hsub : ∀ i : Fin 3, ∀ x ∈ p i, x ∈ R i)
    (hend : ∀ i : Fin 3, (p i).head? = some (a i) ∨ (p i).getLast? = some (a i))
    (hb : ∀ i j : Fin 3, i ≠ j → b i ∈ p i → b j ∉ p j)
    (hnbr : ∀ i : Fin 3, ∃ x ∈ p i, G.Adj v x) :
    VertexCanBeLinkedOntoTriangle G v (a 0) (a 1) (a 2) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hA, hB, hAB, hpp, hedge⟩ := formPrism_family.mp hprism
  refine canBeLinkedOntoTriangle_of_sectors G v a p
    (fun i => {x : V | x ∈ p i}) hA hpath hend (fun i x hx => hx) ?_ ?_ hnbr
  · intro i j hij x hx hxj
    exact FormPrism.paths_disjoint hprism hij (hsub i x hx) (hsub j x hxj)
  · intro i j hij x hx y hy hxy
    rcases (hedge i j hij x (hsub i x hx) y (hsub j y hy)).mp hxy with hcase | hcase
    · exact hcase
    · exact absurd (hcase.2 ▸ hy) (hb i j hij (hcase.1 ▸ hx))

/-! ### Slice properties of induced paths -/

omit [Fintype V] [DecidableEq V] in
/-- A vertex lies in `p.take (k + 1)` exactly when it is `p[t]` for some `t ≤ k`. -/
theorem mem_take_succ_iff_exists_getElem {p : List V} {k : ℕ} {y : V} :
    y ∈ p.take (k + 1) ↔ ∃ (t : ℕ) (ht : t < p.length), t ≤ k ∧ p[t]'ht = y := by
  constructor
  · intro hy
    obtain ⟨t, ht, hty⟩ := List.getElem_of_mem hy
    rw [List.length_take] at ht
    exact ⟨t, by omega, by omega, by rw [← hty]; exact (List.getElem_take ..).symm⟩
  · rintro ⟨t, ht, htk, rfl⟩
    have hlt : t < (p.take (k + 1)).length := by rw [List.length_take]; omega
    have he : (p.take (k + 1))[t]'hlt = p[t]'ht := List.getElem_take ..
    rw [← he]
    exact List.getElem_mem _

omit [Fintype V] [DecidableEq V] in
/-- A vertex lies in `p.take k` exactly when it is `p[t]` for some `t < k`. -/
theorem mem_take_iff_exists_getElem {p : List V} {k : ℕ} {y : V} :
    y ∈ p.take k ↔ ∃ (t : ℕ) (ht : t < p.length), t < k ∧ p[t]'ht = y := by
  constructor
  · intro hy
    obtain ⟨t, ht, hty⟩ := List.getElem_of_mem hy
    rw [List.length_take] at ht
    exact ⟨t, by omega, by omega, by rw [← hty]; exact (List.getElem_take ..).symm⟩
  · rintro ⟨t, ht, htk, rfl⟩
    have hlt : t < (p.take k).length := by rw [List.length_take]; omega
    have he : (p.take k)[t]'hlt = p[t]'ht := List.getElem_take ..
    rw [← he]
    exact List.getElem_mem _

omit [Fintype V] [DecidableEq V] in
/-- A vertex lies in `p.drop k` exactly when it is `p[k + s]` for some `s`. -/
theorem mem_drop_iff_exists_getElem {p : List V} {k : ℕ} {y : V} :
    y ∈ p.drop k ↔ ∃ (s : ℕ) (hs : k + s < p.length), p[k + s]'hs = y := by
  constructor
  · intro hy
    obtain ⟨t, ht, hty⟩ := List.getElem_of_mem hy
    rw [List.length_drop] at ht
    exact ⟨t, by omega, by rw [← hty]; exact (List.getElem_drop ..).symm⟩
  · rintro ⟨s, hs, rfl⟩
    have hlt : s < (p.drop k).length := by rw [List.length_drop]; omega
    have he : (p.drop k)[s]'hlt = p[k + s]'hs := List.getElem_drop ..
    rw [← he]
    exact List.getElem_mem _

omit [Fintype V] [DecidableEq V] in
/-- An initial segment of an induced path from `u` is an induced path from `u` to its last vertex.
-/
theorem isPathFrom_take_succ {G : SimpleGraph V} {p : List V} {u w : V} (hp : IsPathFrom G p u w)
    {k : ℕ} (hk : k < p.length) : IsPathFrom G (p.take (k + 1)) u (p[k]'hk) := by
  obtain ⟨hpl, hhead, -⟩ := hp
  refine ⟨isPathList_take hpl (by omega), ?_, ?_⟩
  · obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hpl.1
    rw [List.take_succ_cons]
    exact hhead
  · have h := getLast?_slice p (i := 0) (j := k) (by omega) hk
    simp only [Nat.sub_zero, List.drop_zero] at h
    exact h

omit [Fintype V] [DecidableEq V] in
/-- A final segment of an induced path to `w` is an induced path from its first vertex to `w`. -/
theorem isPathFrom_drop {G : SimpleGraph V} {p : List V} {u w : V} (hp : IsPathFrom G p u w)
    {k : ℕ} (hk : k < p.length) : IsPathFrom G (p.drop k) (p[k]'hk) w :=
  ⟨isPathList_drop hp.1 hk,
   by rw [List.head?_drop, List.getElem?_eq_getElem hk],
   by rw [List.getLast?_drop, ite_eq_right (by omega)]; exact hp.2.2⟩

/-! ### First and last attachments on an induced path -/

/-- Least index satisfying a predicate. -/
private theorem exists_least {Q : ℕ → Prop} (h : ∃ k, Q k) : ∃ k, Q k ∧ ∀ m, m < k → ¬ Q m := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

omit [Fintype V] [DecidableEq V] in
/-- Let `p` be an induced path from `u` to `w` and let `v` have a neighbour on `p`. Then there is a
position `k` such that `p[k]` is the neighbour of `v` closest to `u`, and `p.take (k + 1)` is an
induced path from `u` to `p[k]` on which `v` has no other neighbour. -/
theorem exists_first_attachment {G : SimpleGraph V} {p : List V} {u w v : V}
    (hp : IsPathFrom G p u w) (hex : ∃ x ∈ p, G.Adj v x) :
    ∃ (k : ℕ) (hk : k < p.length),
      IsPathFrom G (p.take (k + 1)) u (p[k]'hk) ∧
      G.Adj v (p[k]'hk) ∧
      (∀ y ∈ p.take (k + 1), y ∈ p) ∧
      (∀ y ∈ p.take (k + 1), G.Adj v y → y = p[k]'hk) ∧
      (w ∈ p.take (k + 1) ↔ p[k]'hk = w) ∧
      (∀ (t : ℕ) (ht : t < p.length), G.Adj v (p[t]'ht) → k ≤ t) := by
  classical
  have hpos : 0 < p.length := path_length_pos hp.1
  obtain ⟨-, hnd, -⟩ := hp.1
  obtain ⟨k, ⟨hk, hadj⟩, hmin⟩ :
      ∃ k, (∃ hk : k < p.length, G.Adj v (p[k]'hk)) ∧
        ∀ m, m < k → ¬ (∃ hm : m < p.length, G.Adj v (p[m]'hm)) := by
    refine exists_least ?_
    obtain ⟨x, hxp, hadjx⟩ := hex
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hxp
    exact ⟨j, hj, by rw [hjx]; exact hadjx⟩
  have hlast : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hp.2.2 hpos
  refine ⟨k, hk, isPathFrom_take_succ hp hk, hadj, fun y hy => List.mem_of_mem_take hy, ?_, ?_, ?_⟩
  · intro y hy hadjy
    obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hy
    rcases Nat.lt_or_ge t k with hlt | hge
    · exact absurd ⟨ht, hadjy⟩ (hmin t hlt)
    · have htk' : t = k := by omega
      subst htk'
      rfl
  · constructor
    · intro hw
      obtain ⟨t, ht, htk, htw⟩ := mem_take_succ_iff_exists_getElem.mp hw
      have hteq : t = p.length - 1 := by
        rw [← hlast] at htw
        exact hnd.getElem_inj_iff.mp htw
      have hkeq : k = p.length - 1 := by omega
      subst hkeq
      exact hlast
    · intro hkw
      exact mem_take_succ_iff_exists_getElem.mpr ⟨k, hk, le_refl k, hkw⟩
  · intro t ht hadjt
    by_contra hlt
    exact hmin t (by omega) ⟨ht, hadjt⟩

/-- Greatest index below `n` satisfying a predicate. -/
private theorem exists_greatest {Q : ℕ → Prop} : ∀ (n : ℕ), (∃ k, k < n ∧ Q k) →
    ∃ k, k < n ∧ Q k ∧ ∀ m, m < n → Q m → m ≤ k := by
  intro n
  induction n with
  | zero => rintro ⟨k, hk, -⟩; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro hex
    by_cases hQ : Q n
    · exact ⟨n, by omega, hQ, fun m hm _ => by omega⟩
    · have hex' : ∃ k, k < n ∧ Q k := by
        obtain ⟨k, hk, hQk⟩ := hex
        refine ⟨k, ?_, hQk⟩
        rcases (by omega : k < n ∨ k = n) with h | h
        · exact h
        · exact absurd (h ▸ hQk) hQ
      obtain ⟨k, hk, hQk, hmax⟩ := ih hex'
      refine ⟨k, by omega, hQk, ?_⟩
      intro m hm hQm
      rcases (by omega : m < n ∨ m = n) with h | h
      · exact hmax m h hQm
      · exact absurd (h ▸ hQm) hQ

omit [Fintype V] [DecidableEq V] in
/-- Let `p` be an induced path from `u` to `w` and let `v` have a neighbour on `p`. Then there is a
position `k` such that `p[k]` is the neighbour of `v` closest to `w`, and `p.drop k` is an induced
path from `p[k]` to `w` on which `v` has no other neighbour. -/
theorem exists_last_attachment {G : SimpleGraph V} {p : List V} {u w v : V}
    (hp : IsPathFrom G p u w) (hex : ∃ x ∈ p, G.Adj v x) :
    ∃ (k : ℕ) (hk : k < p.length),
      IsPathFrom G (p.drop k) (p[k]'hk) w ∧
      G.Adj v (p[k]'hk) ∧
      (∀ y ∈ p.drop k, y ∈ p) ∧
      (∀ y ∈ p.drop k, G.Adj v y → y = p[k]'hk) ∧
      (u ∈ p.drop k ↔ p[k]'hk = u) ∧
      (∀ (t : ℕ) (ht : t < p.length), G.Adj v (p[t]'ht) → t ≤ k) := by
  classical
  have hpos : 0 < p.length := path_length_pos hp.1
  obtain ⟨-, hnd, -⟩ := hp.1
  obtain ⟨k, hk, ⟨_, hadj⟩, hmax⟩ :
      ∃ k, k < p.length ∧ (∃ h : k < p.length, G.Adj v (p[k]'h)) ∧
        ∀ m, m < p.length → (∃ h : m < p.length, G.Adj v (p[m]'h)) → m ≤ k := by
    refine exists_greatest p.length ?_
    obtain ⟨x, hxp, hadjx⟩ := hex
    obtain ⟨jj, hj, hjx⟩ := List.getElem_of_mem hxp
    exact ⟨jj, hj, hj, by rw [hjx]; exact hadjx⟩
  have hfirst : p[0]'hpos = u := getElem_zero_of_head? hp.2.1 hpos
  refine ⟨k, hk, isPathFrom_drop hp hk, hadj, fun y hy => List.mem_of_mem_drop hy, ?_, ?_, ?_⟩
  · intro y hy hadjy
    obtain ⟨s, hs, rfl⟩ := mem_drop_iff_exists_getElem.mp hy
    have hle := hmax (k + s) hs ⟨hs, hadjy⟩
    have hs0 : s = 0 := by omega
    subst hs0
    rfl
  · constructor
    · intro hu
      obtain ⟨s, hs, hsu⟩ := mem_drop_iff_exists_getElem.mp hu
      rw [← hfirst] at hsu
      have hks := hnd.getElem_inj_iff.mp hsu
      have hk0 : k = 0 := by omega
      subst hk0
      rw [← hfirst]
    · intro hku
      rw [← hfirst] at hku
      have hk0 : k = 0 := hnd.getElem_inj_iff.mp hku
      subst hk0
      exact mem_drop_iff_exists_getElem.mpr ⟨0, by omega, by rw [← hfirst]⟩
  · exact fun t ht hadjt => hmax t ht ⟨ht, hadjt⟩

omit [Fintype V] [DecidableEq V] in
/-- Three disjoint induced paths ending at a triangle `a₁, a₂, a₃`, with edges between them only at
the triangle, each containing a neighbour of `v`, show that `v` can be linked onto the triangle. -/
theorem vertexCanBeLinkedOntoTriangle_of_paths {G : SimpleGraph V} {v a₁ a₂ a₃ : V} {p₁ p₂ p₃ :
    List V}
    (h1 : IsPathList G p₁) (h2 : IsPathList G p₂) (h3 : IsPathList G p₃)
    (d12 : ∀ x ∈ p₁, x ∉ p₂) (d13 : ∀ x ∈ p₁, x ∉ p₃) (d23 : ∀ x ∈ p₂, x ∉ p₃)
    (e1 : p₁.head? = some a₁ ∨ p₁.getLast? = some a₁)
    (e2 : p₂.head? = some a₂ ∨ p₂.getLast? = some a₂)
    (e3 : p₃.head? = some a₃ ∨ p₃.getLast? = some a₃)
    (t12 : G.Adj a₁ a₂) (t13 : G.Adj a₁ a₃) (t23 : G.Adj a₂ a₃)
    (c12 : ∀ x ∈ p₁, ∀ y ∈ p₂, G.Adj x y → x = a₁ ∧ y = a₂)
    (c13 : ∀ x ∈ p₁, ∀ y ∈ p₃, G.Adj x y → x = a₁ ∧ y = a₃)
    (c23 : ∀ x ∈ p₂, ∀ y ∈ p₃, G.Adj x y → x = a₂ ∧ y = a₃)
    (n1 : ∃ x ∈ p₁, G.Adj v x) (n2 : ∃ x ∈ p₂, G.Adj v x) (n3 : ∃ x ∈ p₃, G.Adj v x) :
    VertexCanBeLinkedOntoTriangle G v a₁ a₂ a₃ :=
  ⟨p₁, p₂, p₃, ⟨h1, h2, h3⟩, ⟨d12, d13, d23⟩, ⟨e1, e2, e3⟩,
    ⟨fun x hx y hy => ⟨c12 x hx y hy, by rintro ⟨rfl, rfl⟩; exact t12⟩,
     fun x hx y hy => ⟨c13 x hx y hy, by rintro ⟨rfl, rfl⟩; exact t13⟩,
     fun x hx y hy => ⟨c23 x hx y hy, by rintro ⟨rfl, rfl⟩; exact t23⟩⟩,
    ⟨n1, n2, n3⟩⟩

/-! ### Small combinatorial facts about `Fin 3` -/

/-- Every element of `Fin 3` is `0`, `1` or `2`. -/
theorem fin_three_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

private theorem fin3_third : ∀ i j : Fin 3, i ≠ j → ∃ m : Fin 3, m ≠ i ∧ m ≠ j := by decide

private theorem fin3_cover : ∀ i j m p : Fin 3, i ≠ j → m ≠ i → m ≠ j →
    (p = i ∨ p = j ∨ p = m) := by
  decide

private theorem perm_of_three : ∀ i j m : Fin 3, i ≠ j → i ≠ m → j ≠ m →
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = m := by decide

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

omit [Fintype V] [DecidableEq V] in
/-- A vertex at positive index on `R 0` is not adjacent to `a 1` or `a 2`. -/
private theorem not_adj_a_of_pos_on_path0 {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2)) {j0 : ℕ} (hk0 : j0 + 1 < (R 0).length) :
    ∀ i : Fin 3, i ≠ 0 → ¬ G.Adj ((R 0)[j0 + 1]'hk0) (a i) := by
  obtain ⟨-, -, hABne, hp, hedge⟩ := formPrism_family.mp hprism
  obtain ⟨⟨-, hnd0, -⟩, hhead0?, -⟩ := hp 0
  have hfirst0 : (R 0)[0]'(by omega) = a 0 := getElem_zero_of_head? hhead0? (by omega)
  intro i hi hadj
  have hai : a i ∈ R i := mem_of_head?_eq_some (hp i).2.1
  rcases (hedge 0 i (Ne.symm hi) _ (List.getElem_mem hk0) (a i) hai).mp hadj with hh | hh
  · have h0 : (R 0)[j0 + 1]'hk0 = (R 0)[0]'(by omega) := by rw [hh.1, hfirst0]
    have := hnd0.getElem_inj_iff.mp h0
    omega
  · exact hABne i i hh.2

/-! ### Excluding nonadjacent outer attachments -/

omit [DecidableEq V] [Fintype V] in
/-- If `v` has at most one neighbour in `a` and a neighbour on `R 1` other than `b 1`, then `v`
cannot have two nonadjacent neighbours on `R 0`. -/
private theorem link_nonadjacent [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hA1 : ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (a i) ∧ G.Adj v (a j)))
    {k0 k0' k1 : ℕ} (hk0 : k0 < (R 0).length) (hk0' : k0' < (R 0).length)
    (hk1 : k1 < (R 1).length)
    (hc0 : G.Adj v ((R 0)[k0]'hk0)) (hd0 : G.Adj v ((R 0)[k0']'hk0'))
    (hc1 : G.Adj v ((R 1)[k1]'hk1))
    (hgap : k0 + 1 < k0')
    (hb1 : (R 1)[k1]'hk1 ≠ b 1) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hAtri, -, -, hp, hedge⟩ := formPrism_family.mp hprism
  obtain ⟨⟨-, hnd0, -⟩, -, -⟩ := hp 0
  have hb0nt : b 0 ∉ (R 0).take (k0 + 1) := notMem_take_succ_last (hp 0) (by omega)
  have ha0nd : a 0 ∉ (R 0).drop k0' := notMem_drop_head (hp 0) (by omega)
  have hb1nt : b 1 ∉ (R 1).take (k1 + 1) := notMem_take_succ_last_of_ne (hp 1) hk1 hb1
  have hdisjTD := disjoint_take_succ_drop hnd0 (by omega : k0 < k0')
  have hP3 := glue_drop_reverse_prism hprism hk0' (by omega)
  have hmemP3 : ∀ y : V, y ∈ (R 0).drop k0' ++ (R 2).reverse ↔
      (y ∈ (R 0).drop k0' ∨ y ∈ R 2) := fun y => by rw [List.mem_append, List.mem_reverse]
  have c12 : ∀ x ∈ (R 0).take (k0 + 1), ∀ y ∈ (R 1).take (k1 + 1),
      G.Adj x y → x = a 0 ∧ y = a 1 := by
    intro x hx y hy hadj
    rcases (hedge 0 1 (by decide) x (List.mem_of_mem_take hx) y
      (List.mem_of_mem_take hy)).mp hadj with h | h
    · exact h
    · exact absurd (h.1 ▸ hx) hb0nt
  have c13 : ∀ x ∈ (R 0).take (k0 + 1), ∀ y ∈ (R 0).drop k0' ++ (R 2).reverse,
      G.Adj x y → x = a 0 ∧ y = a 2 := by
    intro x hx y hy hadj
    rcases (hmemP3 y).mp hy with hyD | hy2
    · obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hx
      obtain ⟨s, hs, rfl⟩ := mem_drop_iff_exists_getElem.mp hyD
      have hh := (path_adj_iff (hp 0).1 ht hs).mp hadj
      omega
    · rcases (hedge 0 2 (by decide) x (List.mem_of_mem_take hx) y hy2).mp hadj with h | h
      · exact h
      · exact absurd (h.1 ▸ hx) hb0nt
  have c23 : ∀ x ∈ (R 1).take (k1 + 1), ∀ y ∈ (R 0).drop k0' ++ (R 2).reverse,
      G.Adj x y → x = a 1 ∧ y = a 2 := by
    intro x hx y hy hadj
    rcases (hmemP3 y).mp hy with hyD | hy2
    · rcases (hedge 1 0 (by decide) x (List.mem_of_mem_take hx) y
        (List.mem_of_mem_drop hyD)).mp hadj with h | h
      · exact absurd (h.2 ▸ hyD) ha0nd
      · exact absurd (h.1 ▸ hx) hb1nt
    · rcases (hedge 1 2 (by decide) x (List.mem_of_mem_take hx) y hy2).mp hadj with h | h
      · exact h
      · exact absurd (h.1 ▸ hx) hb1nt
  have hlink := vertexCanBeLinkedOntoTriangle_of_paths (v := v)
    (isPathFrom_take_succ (hp 0) hk0).1 (isPathFrom_take_succ (hp 1) hk1).1 hP3.1
    (fun x hx hx2 => FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 1)
      (List.mem_of_mem_take hx) (List.mem_of_mem_take hx2))
    (fun x hx hx3 => ((hmemP3 x).mp hx3).elim (hdisjTD x hx)
      (FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 2) (List.mem_of_mem_take hx)))
    (fun x hx hx3 => ((hmemP3 x).mp hx3).elim
      (fun h => FormPrism.paths_disjoint hprism (by decide : (1 : Fin 3) ≠ 0)
        (List.mem_of_mem_take hx) (List.mem_of_mem_drop h))
      (FormPrism.paths_disjoint hprism (by decide : (1 : Fin 3) ≠ 2) (List.mem_of_mem_take hx)))
    (Or.inl (isPathFrom_take_succ (hp 0) hk0).2.1) (Or.inl (isPathFrom_take_succ (hp 1) hk1).2.1)
    (Or.inr hP3.2.2)
    (hAtri 0 1 (by decide)) (hAtri 0 2 (by decide)) (hAtri 1 2 (by decide))
    c12 c13 c23
    ⟨(R 0)[k0]'hk0, mem_of_getLast?_eq_some (isPathFrom_take_succ (hp 0) hk0).2.2, hc0⟩
    ⟨(R 1)[k1]'hk1, mem_of_getLast?_eq_some (isPathFrom_take_succ (hp 1) hk1).2.2, hc1⟩
    ⟨(R 0)[k0']'hk0', (hmemP3 _).mpr
      (Or.inl (mem_of_head?_eq_some (isPathFrom_drop (hp 0) hk0').2.1)), hd0⟩
  rcases adj_two_of_linked_onto_triangle G hG v (a 0) (a 1) (a 2) hlink with h | h | h
  exacts [hA1 0 1 (by decide) h, hA1 0 2 (by decide) h, hA1 1 2 (by decide) h]

omit [DecidableEq V] [Fintype V] in
/-- Symmetric version of `link_nonadjacent` obtained by exchanging the two triangles `a` and `b`. -/
private theorem link_nonadjacent_mirror [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hB1 : ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (b i) ∧ G.Adj v (b j)))
    {k0 k0' k1' : ℕ} (hk0 : k0 < (R 0).length) (hk0' : k0' < (R 0).length)
    (hk1' : k1' < (R 1).length)
    (hc0 : G.Adj v ((R 0)[k0]'hk0)) (hd0 : G.Adj v ((R 0)[k0']'hk0'))
    (hd1 : G.Adj v ((R 1)[k1']'hk1'))
    (hgap : k0 + 1 < k0')
    (ha1 : (R 1)[k1']'hk1' ≠ a 1) : False := by
  have hrev : FormPrism G b a (R 0).reverse (R 1).reverse (R 2).reverse := formPrism_swap hprism
  let r0 := (R 0).length - 1 - k0'
  let r0' := (R 0).length - 1 - k0
  let r1 := (R 1).length - 1 - k1'
  have hr0 : r0 < (R 0).reverse.length := by rw [List.length_reverse]; omega
  have hr0' : r0' < (R 0).reverse.length := by rw [List.length_reverse]; omega
  have hr1 : r1 < (R 1).reverse.length := by rw [List.length_reverse]; omega
  have heq0 : (R 0).reverse[r0]'hr0 = (R 0)[k0']'hk0' := by
    rw [List.getElem_reverse]; congr 1; omega
  have heq0' : (R 0).reverse[r0']'hr0' = (R 0)[k0]'hk0 := by
    rw [List.getElem_reverse]; congr 1; omega
  have heq1 : (R 1).reverse[r1]'hr1 = (R 1)[k1']'hk1' := by
    rw [List.getElem_reverse]; congr 1; omega
  exact link_nonadjacent (R := fun i => (R i).reverse) hG hrev hB1 hr0 hr0' hr1
    (heq0 ▸ hd0) (heq0' ▸ hc0) (heq1 ▸ hd1) (by omega) (heq1 ▸ ha1)

/-! ### Excluding a single interior attachment on the first path -/

omit [DecidableEq V] [Fintype V] in
/-- Cross-edge conditions for linking `(R 0)[j0 + 1]` onto the triangle `a`. -/
private theorem link_equal_cross_edges {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    {j0 k1 : ℕ} (hk0 : j0 + 1 < (R 0).length) (hk1 : k1 < (R 1).length)
    (honly0 : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj v ((R 0)[t]'ht) → t = j0 + 1)
    (hno2 : ∀ x ∈ R 2, ¬ G.Adj v x)
    (hb1 : (R 1)[k1]'hk1 ≠ b 1) :
    (∀ x ∈ (R 0).take (j0 + 1), ∀ y ∈ v :: ((R 1).take (k1 + 1)).reverse,
      G.Adj x y → x = a 0 ∧ y = a 1) ∧
    (∀ x ∈ (R 0).take (j0 + 1), ∀ y ∈ (R 0).drop (j0 + 2) ++ (R 2).reverse,
      G.Adj x y → x = a 0 ∧ y = a 2) ∧
    (∀ x ∈ v :: ((R 1).take (k1 + 1)).reverse, ∀ y ∈ (R 0).drop (j0 + 2) ++ (R 2).reverse,
      G.Adj x y → x = a 1 ∧ y = a 2) := by
  obtain ⟨-, -, -, hp, hedge⟩ := formPrism_family.mp hprism
  have hb0nt : b 0 ∉ (R 0).take (j0 + 1) := notMem_take_succ_last (hp 0) hk0
  have ha0nd : a 0 ∉ (R 0).drop (j0 + 2) := notMem_drop_head (hp 0) (by omega)
  have hb1nt : b 1 ∉ (R 1).take (k1 + 1) := notMem_take_succ_last_of_ne (hp 1) hk1 hb1
  have hvC1 : ∀ x ∈ (R 0).take (j0 + 1), ¬ G.Adj v x := by
    intro x hx hadj
    obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hx
    have := honly0 t ht hadj
    omega
  have hvD1 : ∀ x ∈ (R 0).drop (j0 + 2), ¬ G.Adj v x := by
    intro x hx hadj
    obtain ⟨s, hs, rfl⟩ := mem_drop_iff_exists_getElem.mp hx
    have := honly0 (j0 + 2 + s) hs hadj
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hadj
    rw [List.mem_cons, List.mem_reverse] at hy
    rcases hy with rfl | h
    · exact absurd hadj.symm (hvC1 x hx)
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
    rw [List.mem_cons, List.mem_reverse] at hx
    rw [List.mem_append, List.mem_reverse] at hy
    rcases hx with rfl | hx1
    · rcases hy with h | h
      · exact absurd hadj (hvD1 y h)
      · exact absurd hadj (hno2 y h)
    · rcases hy with h | h
      · rcases (hedge 1 0 (by decide) x (List.mem_of_mem_take hx1) y
          (List.mem_of_mem_drop h)).mp hadj with hh | hh
        · exact absurd (hh.2 ▸ h) ha0nd
        · exact absurd (hh.1 ▸ hx1) hb1nt
      · rcases (hedge 1 2 (by decide) x (List.mem_of_mem_take hx1) y h).mp hadj with hh | hh
        · exact hh
        · exact absurd (hh.1 ▸ hx1) hb1nt

omit [DecidableEq V] [Fintype V] in
/-- If `v` has a unique neighbour `(R 0)[j0 + 1]` on `R 0`, no neighbour on `R 2`, and its first
neighbour on `R 1` is not `b 1`, then `(R 0)[j0 + 1]` links onto `a`, a contradiction. -/
private theorem link_equal [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hvK : ∀ i : Fin 3, v ∉ R i)
    {j0 k1 : ℕ} (hk0 : j0 + 1 < (R 0).length) (hk1 : k1 < (R 1).length)
    (hc0 : G.Adj v ((R 0)[j0 + 1]'hk0)) (hc1 : G.Adj v ((R 1)[k1]'hk1))
    (honly0 : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj v ((R 0)[t]'ht) → t = j0 + 1)
    (hmin1 : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj v ((R 1)[t]'ht) → k1 ≤ t)
    (hno2 : ∀ x ∈ R 2, ¬ G.Adj v x)
    (hb1 : (R 1)[k1]'hk1 ≠ b 1) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hAtri, -, -, hp, -⟩ := formPrism_family.mp hprism
  have hj0 : j0 < (R 0).length := by omega
  obtain ⟨⟨-, hnd0, -⟩, -, -⟩ := hp 0
  obtain ⟨⟨-, hnd1, -⟩, -, -⟩ := hp 1
  have hP2 : IsPathFrom G (v :: ((R 1).take (k1 + 1)).reverse) v (a 1) := by
    refine isPathFrom_cons (isPathFrom_reverse (isPathFrom_take_succ (hp 1) hk1)) hc1 ?_ ?_
    · rw [List.mem_reverse]
      exact fun hc => hvK 1 (List.mem_of_mem_take hc)
    · intro x hx hxne hadj
      rw [List.mem_reverse] at hx
      obtain ⟨t, ht, htk, rfl⟩ := mem_take_succ_iff_exists_getElem.mp hx
      exact hxne (hnd1.getElem_inj_iff.mpr (by have := hmin1 t ht hadj; omega : t = k1))
  have hmemP2 : ∀ x : V, x ∈ v :: ((R 1).take (k1 + 1)).reverse ↔
      (x = v ∨ x ∈ (R 1).take (k1 + 1)) := fun x => by rw [List.mem_cons, List.mem_reverse]
  have hmemP3 : ∀ y : V, y ∈ (R 0).drop (j0 + 2) ++ (R 2).reverse ↔
      (y ∈ (R 0).drop (j0 + 2) ∨ y ∈ R 2) := fun y => by rw [List.mem_append, List.mem_reverse]
  obtain ⟨hP3l, hP3e, hP3n⟩ := drop_append_reverse_path_and_nbr hprism hk0
  obtain ⟨c12, c13, c23⟩ := link_equal_cross_edges hprism hk0 hk1 honly0 hno2 hb1
  have hdisjTD := disjoint_take_succ_drop hnd0 (by omega : j0 < j0 + 2)
  have hlink := vertexCanBeLinkedOntoTriangle_of_paths (v := (R 0)[j0 + 1]'hk0)
    (isPathFrom_take_succ (hp 0) hj0).1 hP2.1 hP3l
    (fun x hx hx2 => ((hmemP2 x).mp hx2).elim
      (fun h => hvK 0 (h ▸ List.mem_of_mem_take hx))
      (fun h => FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 1)
        (List.mem_of_mem_take hx) (List.mem_of_mem_take h)))
    (fun x hx hx3 => ((hmemP3 x).mp hx3).elim (hdisjTD x hx)
      (FormPrism.paths_disjoint hprism (by decide : (0 : Fin 3) ≠ 2) (List.mem_of_mem_take hx)))
    (fun x hx hx3 => ((hmemP2 x).mp hx).elim
      (fun h => ((hmemP3 x).mp hx3).elim
        (fun hd => hvK 0 (h ▸ List.mem_of_mem_drop hd)) (fun h2 => hvK 2 (h ▸ h2)))
      (fun hx1 => ((hmemP3 x).mp hx3).elim
        (fun h => FormPrism.paths_disjoint hprism (by decide : (1 : Fin 3) ≠ 0)
          (List.mem_of_mem_take hx1) (List.mem_of_mem_drop h))
        (FormPrism.paths_disjoint hprism (by decide : (1 : Fin 3) ≠ 2)
          (List.mem_of_mem_take hx1))))
    (Or.inl (isPathFrom_take_succ (hp 0) hj0).2.1) (Or.inr hP2.2.2) (Or.inr hP3e)
    (hAtri 0 1 (by decide)) (hAtri 0 2 (by decide)) (hAtri 1 2 (by decide))
    c12 c13 c23
    ⟨(R 0)[j0]'hj0, mem_of_getLast?_eq_some (isPathFrom_take_succ (hp 0) hj0).2.2,
      (path_adj_succ (hp 0).1 hk0).symm⟩
    ⟨v, (hmemP2 v).mpr (Or.inl rfl), hc0.symm⟩
    hP3n
  have hnotA := not_adj_a_of_pos_on_path0 hprism hk0
  rcases adj_two_of_linked_onto_triangle G hG ((R 0)[j0 + 1]'hk0) (a 0) (a 1) (a 2) hlink with
    h | h | h
  exacts [hnotA 1 (by decide) h.2, hnotA 2 (by decide) h.2, hnotA 1 (by decide) h.1]

omit [DecidableEq V] [Fintype V] in
/-- Symmetric version of `link_equal` obtained by exchanging the two triangles `a` and `b`. -/
private theorem link_equal_mirror [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hvK : ∀ i : Fin 3, v ∉ R i)
    {m0 k1 : ℕ} (hm0lt : m0 < (R 0).length) (hm0 : m0 + 1 < (R 0).length)
    (hk1 : k1 < (R 1).length)
    (hc0 : G.Adj v ((R 0)[m0]'hm0lt)) (hc1 : G.Adj v ((R 1)[k1]'hk1))
    (honly0 : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj v ((R 0)[t]'ht) → t = m0)
    (hmax1 : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj v ((R 1)[t]'ht) → t ≤ k1)
    (hno2 : ∀ x ∈ R 2, ¬ G.Adj v x)
    (ha1 : (R 1)[k1]'hk1 ≠ a 1) : False := by
  have hrev : FormPrism G b a (R 0).reverse (R 1).reverse (R 2).reverse := formPrism_swap hprism
  let j0 := (R 0).length - 2 - m0
  let r1 := (R 1).length - 1 - k1
  have hj01 : j0 + 1 < (R 0).reverse.length := by rw [List.length_reverse]; omega
  have hr1 : r1 < (R 1).reverse.length := by rw [List.length_reverse]; omega
  have heq0 : (R 0).reverse[j0 + 1]'hj01 = (R 0)[m0]'hm0lt := by
    rw [List.getElem_reverse]; congr 1; omega
  have heq1 : (R 1).reverse[r1]'hr1 = (R 1)[k1]'hk1 := by
    rw [List.getElem_reverse]; congr 1; omega
  refine link_equal (R := fun i => (R i).reverse) hG hrev
    (fun i h => hvK i (List.mem_reverse.mp h)) hj01 hr1
    (heq0 ▸ hc0) (heq1 ▸ hc1) ?_ ?_ (fun x hx => hno2 x (List.mem_reverse.mp hx)) (heq1 ▸ ha1)
  · intro t ht hadj
    rw [List.getElem_reverse] at hadj
    have hlen : t < (R 0).length := by rw [List.length_reverse] at ht; exact ht
    have hidx := honly0 ((R 0).length - 1 - t) (by omega) hadj
    omega
  · intro t ht hadj
    rw [List.getElem_reverse] at hadj
    have hlen : t < (R 1).length := by rw [List.length_reverse] at ht; exact ht
    have hidx := hmax1 ((R 1).length - 1 - t) (by omega) hadj
    omega

/-! ### Neighbours on all three prism paths -/

omit [Fintype V] [DecidableEq V] in
/-- If the first neighbour of `v` on `p` is its last vertex `w`, then `w` is the only neighbour of
`v` on `p`. -/
private theorem eq_last_of_first_attachment_eq_last {G : SimpleGraph V} {p : List V} {u w v : V}
    (hp : IsPathFrom G p u w) {k : ℕ} (hk : k < p.length)
    (hmin : ∀ y ∈ p.take (k + 1), G.Adj v y → y = p[k]'hk)
    (hkw : p[k]'hk = w) {y : V} (hy : y ∈ p) (hadj : G.Adj v y) : y = w := by
  obtain ⟨⟨-, hnd, -⟩, -, hlast?⟩ := hp
  have hlast : p[p.length - 1]'(by omega) = w := getElem_last_of_getLast? hlast? (by omega)
  have hkeq : k = p.length - 1 := hnd.getElem_inj_iff.mp (by rw [hkw, hlast])
  have hteq : p.take (k + 1) = p := by
    have hklen : k + 1 = p.length := by omega
    rw [hklen, List.take_length]
  rw [← hkw]
  exact hmin y (by rw [hteq]; exact hy) hadj

omit [DecidableEq V] [Fintype V] in
/-- If `v` has neighbours on all three paths of the prism, its attachments are not local, and `v`
has at most one neighbour in the triangle `a`, then the outcome holds for the one-vertex path `[v]`.
-/
theorem prismPathOutcome_of_neighbours_on_all_paths [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V}
    {R : Fin 3 → List V}
    {K X : Set V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (hXdef : ∀ x : V, x ∈ X ↔ (x ∈ K ∧ G.Adj x v))
    (hXloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) X)
    (hA1 : ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (a i) ∧ G.Adj v (a j)))
    (hmeet : ∀ i : Fin 3, ∃ x ∈ R i, G.Adj v x) :
    PrismPathOutcome G a b R K [v] v v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  have hKR : ∀ x : V, x ∈ K → ∃ i : Fin 3, x ∈ R i := by
    intro x hx
    rw [hK] at hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  choose k hk hCpath hCadj hCsub hCmin hCb _ using
    fun i : Fin 3 => exists_first_attachment (hp i) (hmeet i)
  have honly : ∀ i : Fin 3, (R i)[k i]'(hk i) = b i → ∀ y ∈ R i, G.Adj v y → y = b i :=
    fun i hbi _ hy hadj => eq_last_of_first_attachment_eq_last (hp i) (hk i) (hCmin i) hbi hy hadj
  have htwo : ∃ i j : Fin 3, i ≠ j ∧
      (R i)[k i]'(hk i) = b i ∧ (R j)[k j]'(hk j) = b j := by
    by_contra hcon
    have hb : ∀ i j : Fin 3, i ≠ j →
        b i ∈ (R i).take (k i + 1) → b j ∉ (R j).take (k j + 1) :=
      fun i j hij hbi hbj => hcon ⟨i, j, hij, (hCb i).mp hbi, (hCb j).mp hbj⟩
    have hlink := link_onto_A hprism v (fun i => (R i).take (k i + 1))
      (fun i => isPathList_take (hp i).1 (by omega)) (fun i y hy => hCsub i y hy)
      (fun i => Or.inl (hCpath i).2.1) hb
      (fun i => ⟨(R i)[k i]'(hk i), mem_of_getLast?_eq_some (hCpath i).2.2, hCadj i⟩)
    rcases adj_two_of_linked_onto_triangle G hG v (a 0) (a 1) (a 2) hlink with h | h | h
    exacts [hA1 0 1 (by decide) h, hA1 0 2 (by decide) h, hA1 1 2 (by decide) h]
  obtain ⟨i, j, hij, hbi, hbj⟩ := htwo
  obtain ⟨m, hmi, hmj⟩ := fin3_third i j hij
  have hvb : ∀ t : Fin 3, (R t)[k t]'(hk t) = b t → G.Adj v (b t) := by
    intro t ht
    obtain ⟨x, hx, hadjx⟩ := hmeet t
    rwa [← honly t ht x hx hadjx]
  -- Since `X` is not local, `v` has a neighbour on `R m` other than `b m`.
  obtain ⟨y, hyR, hyadj, hyne⟩ : ∃ y : V, y ∈ R m ∧ G.Adj v y ∧ y ≠ b m := by
    by_contra hcon
    apply hXloc
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    intro x hxX
    obtain ⟨hxK, hxadj⟩ := (hXdef x).mp hxX
    obtain ⟨t, hxt⟩ := hKR x hxK
    have hxb : x = b t := by
      rcases fin3_cover i j m t hij hmi hmj with rfl | rfl | rfl
      · exact honly t hbi x hxt hxadj.symm
      · exact honly t hbj x hxt hxadj.symm
      · by_contra hne
        exact hcon ⟨x, hxt, hxadj.symm, hne⟩
    rw [hxb]
    rcases fin_three_cases t with rfl | rfl | rfl <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := perm_of_three i j m hij (Ne.symm hmi) (Ne.symm hmj)
  refine ⟨fun t => b (σ t), fun t => a (σ t), fun t => R (σ t), σ, rfl,
    Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inr (Or.inr ⟨?_, ?_, ⟨y, ?_, ?_, ?_⟩, ?_⟩))⟩
  · dsimp only; rw [hσ0]; exact hvb i hbi
  · dsimp only; rw [hσ1]; exact hvb j hbj
  · dsimp only; rw [hσ2]; exact hyR
  · dsimp only; rw [hσ2]; exact hyne
  · exact hyadj
  · intro x hx kk hkkK _ hadj
    have hxv : x = v := List.mem_singleton.mp hx
    subst hxv
    obtain ⟨t, hkt⟩ := hKR kk hkkK
    rcases fin3_cover i j m t hij hmi hmj with rfl | rfl | rfl
    · refine Or.inl ⟨rfl, Or.inl ?_⟩
      dsimp only; rw [hσ0]; exact honly t hbi kk hkt hadj
    · refine Or.inl ⟨rfl, Or.inr ?_⟩
      dsimp only; rw [hσ1]; exact honly t hbj kk hkt hadj
    · refine Or.inr ⟨rfl, ?_⟩
      dsimp only; rw [hσ2]; exact hkt

/-! ### Neighbours on exactly two prism paths -/

omit [Fintype V] [DecidableEq V] in
/-- If `v` has a single neighbour at an endpoint of `R 0` and all its neighbours on `R 1` lie at
the same triangle, then its attachments are local. -/
private theorem localForPrism_of_endpoint_attachments {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} {X : Set V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hXR : ∀ x : V, x ∈ X → (x ∈ R 0 ∨ x ∈ R 1) ∧ G.Adj v x)
    {k0 k1 k1' : ℕ} (hk0 : k0 < (R 0).length) (hk1 : k1 < (R 1).length) (hk1' : k1' < (R 1).length)
    (hk1le : k1 ≤ k1')
    (honlyR0 : ∀ x ∈ R 0, G.Adj v x → x = (R 0)[k0]'hk0)
    (hk1min : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj v ((R 1)[t]'ht) → k1 ≤ t)
    (hk1max : ∀ (t : ℕ) (ht : t < (R 1).length), G.Adj v ((R 1)[t]'ht) → t ≤ k1')
    (hbr1 : ¬ (1 ≤ k0 ∧ (R 1)[k1]'hk1 ≠ b 1))
    (hbr2 : ¬ (k0 + 1 < (R 0).length ∧ (R 1)[k1']'hk1' ≠ a 1)) :
    LocalForPrism a b (R 0) (R 1) (R 2) X := by
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  have hlen2 := FormPrism.two_le_length hprism
  obtain ⟨⟨-, hnd1, -⟩, hhead1?, hlast1?⟩ := hp 1
  have hfirst0 : (R 0)[0]'(by have := hlen2 0; omega) = a 0 :=
    getElem_zero_of_head? (hp 0).2.1 (by have := hlen2 0; omega)
  have hlast0 : (R 0)[(R 0).length - 1]'(by have := hlen2 0; omega) = b 0 :=
    getElem_last_of_getLast? (hp 0).2.2 (by have := hlen2 0; omega)
  have hfirst1 : (R 1)[0]'(by have := hlen2 1; omega) = a 1 :=
    getElem_zero_of_head? hhead1? (by have := hlen2 1; omega)
  have hlast1 : (R 1)[(R 1).length - 1]'(by have := hlen2 1; omega) = b 1 :=
    getElem_last_of_getLast? hlast1? (by have := hlen2 1; omega)
  rcases Nat.eq_zero_or_pos k0 with hk00 | hk0pos
  · have hd1a : (R 1)[k1']'hk1' = a 1 := by
      by_contra hcon
      exact hbr2 ⟨by have := hlen2 0; omega, hcon⟩
    have hk1'0 : k1' = 0 := hnd1.getElem_inj_iff.mp (by rw [hd1a, hfirst1])
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    intro x hxX
    obtain ⟨hx01, hxadj⟩ := hXR x hxX
    rcases hx01 with hx0 | hx1
    · have hxa0 : x = a 0 := by rw [honlyR0 x hx0 hxadj, ← hfirst0]; congr 1
      rw [hxa0]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or]
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx1
      have hle := hk1max t ht hxadj
      have hta1 : (R 1)[t]'ht = a 1 := by rw [← hfirst1]; congr 1; omega
      rw [hta1]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  · have hc1b : (R 1)[k1]'hk1 = b 1 := by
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
    have hc0b : (R 0)[k0]'hk0 = b 0 := by rw [← hlast0]; congr 1; omega
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    intro x hxX
    obtain ⟨hx01, hxadj⟩ := hXR x hxX
    rcases hx01 with hx0 | hx1
    · rw [honlyR0 x hx0 hxadj, hc0b]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or]
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx1
      have hle := hk1min t ht hxadj
      have htb1 : (R 1)[t]'ht = b 1 := by rw [← hlast1]; congr 1; omega
      rw [htb1]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

omit [DecidableEq V] [Fintype V] in
/-- If `v` is off the prism, has neighbours on the first two paths and none on the third, and its
attachments are not local, then `v` has two distinct neighbours on the first path. -/
theorem exists_two_neighbours_on_first_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {a b :
    Fin 3 → V}
    {R : Fin 3 → List V} {K X : Set V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (hXdef : ∀ x : V, x ∈ X ↔ (x ∈ K ∧ G.Adj x v))
    (hXloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) X)
    (hvK : ∀ i : Fin 3, v ∉ R i)
    (hmeet0 : ∃ x ∈ R 0, G.Adj v x) (hmeet1 : ∃ x ∈ R 1, G.Adj v x)
    (hno2 : ∀ x ∈ R 2, ¬ G.Adj v x) :
    ∃ x ∈ R 0, ∃ y ∈ R 0, x ≠ y ∧ G.Adj v x ∧ G.Adj v y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  obtain ⟨⟨-, hnd0, -⟩, -, -⟩ := hp 0
  have hXR : ∀ x : V, x ∈ X → (x ∈ R 0 ∨ x ∈ R 1) ∧ G.Adj v x := by
    intro x hxX
    obtain ⟨hxK, hxadj⟩ := (hXdef x).mp hxX
    rw [hK] at hxK
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hxK
    refine ⟨?_, hxadj.symm⟩
    rcases hxK with (hx0 | hx1) | hx2
    · exact Or.inl hx0
    · exact Or.inr hx1
    · exact absurd hxadj.symm (hno2 x hx2)
  obtain ⟨k0, hk0, _, hc0adj, _, _, _, hk0min⟩ := exists_first_attachment (hp 0) hmeet0
  obtain ⟨k0', hk0', _, hd0adj, _, _, _, hk0max⟩ := exists_last_attachment (hp 0) hmeet0
  obtain ⟨k1, hk1, _, hc1adj, _, _, _, hk1min⟩ := exists_first_attachment (hp 1) hmeet1
  obtain ⟨k1', hk1', _, hd1adj, _, _, _, hk1max⟩ := exists_last_attachment (hp 1) hmeet1
  rcases Nat.lt_or_ge k0 k0' with hlt | hge
  · exact ⟨(R 0)[k0]'hk0, List.getElem_mem _, (R 0)[k0']'hk0', List.getElem_mem _,
      fun hc => absurd (hnd0.getElem_inj_iff.mp hc) (by omega), hc0adj, hd0adj⟩
  exfalso
  have honly0 : ∀ (t : ℕ) (ht : t < (R 0).length), G.Adj v ((R 0)[t]'ht) → t = k0 := by
    intro t ht hadj
    have h1 := hk0min t ht hadj
    have h2 := hk0max t ht hadj
    omega
  have honlyR0 : ∀ x ∈ R 0, G.Adj v x → x = (R 0)[k0]'hk0 := by
    intro x hx hadj
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    exact hnd0.getElem_inj_iff.mpr (honly0 t ht hadj)
  by_cases hbr1 : 1 ≤ k0 ∧ (R 1)[k1]'hk1 ≠ b 1
  · obtain ⟨j0, hj0⟩ : ∃ j0, k0 = j0 + 1 := ⟨k0 - 1, by omega⟩
    subst hj0
    exact link_equal hG hprism hvK hk0 hk1 hc0adj hc1adj honly0 hk1min hno2 hbr1.2
  by_cases hbr2 : k0 + 1 < (R 0).length ∧ (R 1)[k1']'hk1' ≠ a 1
  · exact link_equal_mirror hG hprism hvK hk0 hbr2.1 hk1' hc0adj hd1adj honly0 hk1max hno2 hbr2.2
  exact hXloc (localForPrism_of_endpoint_attachments hprism hXR hk0 hk1 hk1'
    (hk1min k1' hk1' hd1adj) honlyR0 hk1min hk1max hbr1 hbr2)

omit [DecidableEq V] [Fintype V] in
/-- Suppose `v` is not major and has neighbours at positions `k0 ≤ k0'` on the first path and `k1 <
k1'` on the second path. Then `k0' ≤ k0 + 1`, so the two outer neighbours on the first path are
equal or adjacent. -/
theorem attachment_indices_consecutive [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {a b : Fin
    3 → V}
    {R : Fin 3 → List V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hmajsplit : (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (a i) ∧ G.Adj v (a j))) ∨
      (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (b i) ∧ G.Adj v (b j))))
    {k0 k0' k1 k1' : ℕ} (hk0 : k0 < (R 0).length) (hk0' : k0' < (R 0).length)
    (hk1 : k1 < (R 1).length) (hk1' : k1' < (R 1).length)
    (hc0adj : G.Adj v ((R 0)[k0]'hk0)) (hd0adj : G.Adj v ((R 0)[k0']'hk0'))
    (hc1adj : G.Adj v ((R 1)[k1]'hk1)) (hd1adj : G.Adj v ((R 1)[k1']'hk1'))
    (hk1lt : k1 < k1') : k0' ≤ k0 + 1 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, hp, -⟩ := formPrism_family.mp hprism
  have hlen2 := FormPrism.two_le_length hprism
  obtain ⟨⟨-, hnd1, -⟩, hhead1?, hlast1?⟩ := hp 1
  have hfirst1 : (R 1)[0]'(by have := hlen2 1; omega) = a 1 :=
    getElem_zero_of_head? hhead1? (by have := hlen2 1; omega)
  have hlast1 : (R 1)[(R 1).length - 1]'(by have := hlen2 1; omega) = b 1 :=
    getElem_last_of_getLast? hlast1? (by have := hlen2 1; omega)
  by_contra hcon
  have hgap : k0 + 1 < k0' := by omega
  have hc1neb : (R 1)[k1]'hk1 ≠ b 1 := by
    intro h
    have := hnd1.getElem_inj_iff.mp (h.trans hlast1.symm)
    omega
  have hd1nea : (R 1)[k1']'hk1' ≠ a 1 := by
    intro h
    have := hnd1.getElem_inj_iff.mp (h.trans hfirst1.symm)
    omega
  rcases hmajsplit with hA1 | hB1
  · exact link_nonadjacent hG hprism hA1 hk0 hk0' hk1 hc0adj hd0adj hc1adj hgap hc1neb
  · exact link_nonadjacent_mirror hG hprism hB1 hk0 hk0' hk1' hc0adj hd0adj hd1adj hgap hd1nea

end PaperLib.PerfectGraph
end
